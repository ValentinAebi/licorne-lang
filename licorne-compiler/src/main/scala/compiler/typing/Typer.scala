package compiler.typing

import compiler.backend.{Erasure, NonBoxingTypesConverter, RuntimeTypes}
import compiler.datastructures.Graph
import compiler.ircornegen.FormulasCompilation.{ResolTargetsHandlingMode, convertFormulaToIR}
import compiler.identifiers.*
import compiler.irs.ircorne.*
import compiler.irs.ircorne.Formulas.*
import compiler.irs.ircorne.FormulasDsl.-
import compiler.irs.ircorne.IRcorne.*
import compiler.irs.ircorne.IRcorne.HybridCastMode.{AssertNonNull, AssertPredicate}
import compiler.lang
import compiler.lang.*
import compiler.lang.Field.*
import compiler.lang.Types.*
import compiler.lang.Types.PrimitiveType.*
import compiler.lang.Variance.*
import compiler.pipeline.CompilationStep
import compiler.reasoning.*
import compiler.reasoning.FormulasSimplification.{linearize, simplifyBool, simplifyFormula}
import compiler.reporting.Errors.ErrorReporter
import compiler.reporting.Position
import compiler.stdlib.StdLib
import compiler.stdlib.StdLib.{arrayLTypeId, sizeFunId, stringLTypeId, stringType}
import compiler.typing.HandlerContext.*
import compiler.typing.contexts.{ResolutionContext, *}
import compiler.typing.contexts.ResolutionContext.{FieldResolResult, FuncResolResult}
import compiler.typing.contexts.SubtypingContext.{DowncastTargetCheckResult, SubtypeCheckingMode}
import compiler.typing.contexts.SubtypingContext.SubtypeCheckingMode.CheckOnly
import compiler.typing.contexts.TypeParamsContext.processTypeParamsAccumulating
import compiler.util.{SeqSet, asIterableOfType, findInstance, findUnique, mapVals}
import compiler.valproxies.{BranchingInfo, ProxyStore}
import compiler.valuesconversion.GlobalValuesContext
import compiler.valuesconversion.LocalValuesContext.*

import scala.collection.immutable.SeqMap
import scala.collection.mutable
import scala.reflect.ClassTag
import scala.util.boundary


final class Typer(
                   executionEnvirOpt: Option[ExecutionEnvironment],
                   dealiasingCtx: DealiasingContext,
                   resolutionCtx: ResolutionContext,
                   typeVarsCtx: TypeVariablesContext,
                   subtypingCtx: SubtypingContext,
                   meetJoin: MeetJoinComputer,
                   proxyStore: ProxyStore,
                   typeCandidatesStore: TypeCandidatesStore,
                   heapVarsTypeStore: HeapVarsTypeStore,
                   solver: Solver,
                   typeSimplifier: TypeSimplifier,
                   absInt: AbstractInterpreter,
                   globalValuesCtx: GlobalValuesContext,
                   er: ErrorReporter,
                   closuresCollectorOpt: Option[ClosuresCollector],
                   allowWriteToIR: Boolean = true
                 )(using CompilationStep) {

  // @formatter:off
  private given DealiasingContext = dealiasingCtx
  private given ResolutionContext = resolutionCtx
  private given SubtypingContext = subtypingCtx
  private given MeetJoinComputer = meetJoin
  private given ProxyStore = proxyStore
  private given Solver = solver
  private given TypeSimplifier = typeSimplifier
  private given Typer = this
  private given GlobalValuesContext = globalValuesCtx
  // @formatter:on

  import globalValuesCtx.itValue

  def copyNotAllowedToWriteToIR: Typer = Typer(executionEnvirOpt, dealiasingCtx, resolutionCtx, typeVarsCtx, subtypingCtx,
    meetJoin, proxyStore, typeCandidatesStore, heapVarsTypeStore, solver, typeSimplifier, absInt, globalValuesCtx, er,
    closuresCollectorOpt, allowWriteToIR = false)

  def typeScopeInstructions(scope: Scope, branchInfo: BranchingInfo, scopeKind: ScopeKind = ScopeKind.NotAFunc)
                           (using TypingTryContext, HandlerContext, TypeParamsContext): Unit = {
    solver.onNewFrame {
      scope.resetHasExited()
      scope.forTraversal { instrIter =>
        applyBranchInfo(scope, branchInfo, checkDeadCode = scopeKind == ScopeKind.NotAFunc)
        var stop = false
        while (instrIter.hasNext && !stop) {
          val instr = instrIter.next()
          instr match {
            case Return(retVal) if !scope.hasNonNothingTypeFor(retVal) => ()
            case AssignVal(_, src) if src == globalValuesCtx.unitVal => ()
            case _ =>
              scope.reportHasExitedIfNeeded(er, instr.getPosition)
          }
          if (scope.hasExited) {
            stop = true
          } else {
            typeInstr(instr, scope, branchInfo)
          }
        }

        def isProvablyUnit(tpe: Type): Boolean = tpe match {
          case UnitType => true
          case TernaryType(cond, left, right) if solver.canProve(cond) => isProvablyUnit(left)
          case TernaryType(cond, left, right) if solver.canDisprove(cond) => isProvablyUnit(right)
          case _ => false
        }

        scopeKind match {
          case ScopeKind.ClosureBody(retType) if !retType.isResolved =>
            retType.resolve(UnitType)
          case _ => ()
        }
        scopeKind.retTypeOpt.foreach { expRetType =>
          val methodOrClosureDescr = scopeKind match {
            case ScopeKind.FuncBody(funId, retType) => s"method $funId"
            case ScopeKind.ClosureBody(retType) => "closure"
            case ScopeKind.NotAFunc => throw AssertionError()
          }
          expRetType.allTypeVariables.find(!_.isResolved) match {
            case Some(tv) =>
              er.reportError(s"type variable $tv in the result type of $methodOrClosureDescr could not be resolved", scope.getPosition)
            case None =>
              if (!scope.hasExited && !isProvablyUnit(typeSimplifier.simplifyType(dealiasingCtx.dealiasType(expRetType.withTypeVarsExpanded)))) {
                er.reportError(s"missing return in non-$UnitType $methodOrClosureDescr", scope.getPosition)
              }
          }
        }
      }
    }
    for ((f1, f2) <- scope.persistingEqualities) {
      solver.assertEq(f1, f2, SimplifiedType.from(scope.getCurrentTypeOf(f1)))
    }
  }

  def typeInstr(instr: RealInstr, currScope: Scope, branchInfo: BranchingInfo)
               (using tryCtx: TypingTryContext, handlerCtx: HandlerContext, typeParamsCtx: TypeParamsContext): Unit = {

    def saveEquality(f1: Formula, f2: Formula, persist: Boolean = false): Unit = {
      if (f1.isPure && f2.isPure) {
        currScope.eMerge(f1, f2, persist)
        solver.assertEq(f1, f2, SimplifiedType.from(currScope.getCurrentTypeOf(f1)))
      }
    }

    instr match {

      case loop@Loop(condScope, condVal, bodyScope, unsortedLoopVars) =>
        removeIrrelevantVarEvolutions(currScope, unsortedLoopVars)
        val sortedLoopVars = sortLoopVarsAccordingToDependencies(unsortedLoopVars)
        loop.variables = sortedLoopVars
        preResolvePureFunCalls(condScope, condScope)
        val (infoIfCondTrueFirstGuess, _) = proxyStore.extractRawBranchingInfos(condVal, branchInfo, currScope)
        val initValsSubst = sortedLoopVars.map(lvd => lvd.inCondVal -> lvd.beforeLoopVal).toMap[IdValue, Formula]
        val canProveLoopEntered = solver.canProve(proxyStore.developDeep(condVal).substitute(initValsSubst))
        if (canProveLoopEntered) {
          loop.markProvablyEntered()
        }
        val loopIdxVal = sortedLoopVars.flatMap(_.variableEvolutionOpt).find(_.isTrivialIncByOne) match {
          case Some(rec) => rec.inductVal
          case None => currScope.newIntermediate(s"loopidx@${loop.getPosition.map(_.lineColonColumn).getOrElse("??")}")
        }
        val iterCntOpt = proxyStore.developNearest(condVal).splitConjuncts
          .map(inferIterationsCnt(_, sortedLoopVars, loopIdxVal))
          .asIterableOfType[Some[Formula]]
          .flatMap { individualCounts =>
            val mins = solver.discardNonMins(individualCounts.map(_.value))
            Option.when(mins.size == 1)(mins.head)
          }
        iterCntOpt.foreach { iterCnt =>
          loop.setInferredIterCnt(iterCnt)
        }
        val beforeLoopValAssumptions = sortedLoopVars.map(lvd => lvd.beforeLoopVal -> bodyScope.getCurrentTypeOf(lvd.beforeLoopVal)).toMap
        val feedbackTypeAssumptions = mutable.Map.from(beforeLoopValAssumptions)
        val deferredAfterLoopTypes = mutable.ListBuffer.empty[(Scope, IdValue, Type)]
        for (varData@LoopVarData(varId, beforeLoopVal, inCondVal, bodyLastVal, varDefScope) <- sortedLoopVars) {
          (for {
            varEvol <- varData.variableEvolutionOpt
            if subtypingCtx.isSubtype(currScope.getCurrentTypeOf(beforeLoopVal), IntType)(using CheckOnly)
            (monotonicityLowerBounds, monotonicityUpperBounds) <- varEvol.computeMonotonicity(this.copyNotAllowedToWriteToIR, solver, bodyScope)
          } yield {
            val (smartcastLowerBounds, smartcastUpperBounds) = infoIfCondTrueFirstGuess.boundsFor(inCondVal, solver)
            val (closedFormLowerBoundsBody, closedFormUpperBoundsBody) = inferBoundsFromLoopClosedFormAnalysis(varEvol, iterCntOpt, loopIdxVal, cnt => IntRangeType(0, cnt - 1))
            val inferredInBodyType = boundsToRange(
              monotonicityLowerBounds ++ smartcastLowerBounds ++ closedFormLowerBoundsBody,
              monotonicityUpperBounds ++ smartcastUpperBounds ++ closedFormUpperBoundsBody
            )
            val inBodyType = currScope.getLocalValuesContextUnsafe.valueOf(varId).declOpt match {
              case Some(LocalDecl(_, tpe)) => typeSimplifier.simplifyType(IntersectionType(tpe, inferredInBodyType))
              case None => inferredInBodyType
            }
            feedbackTypeAssumptions(inCondVal) = inBodyType
            feedbackTypeAssumptions.addAll(varEvol.induct.idValsDependencies.flatMap(idVal => if feedbackTypeAssumptions.contains(idVal) then None else {
              val currType = currScope.getCurrentTypeOf(proxyStore.developDeep(idVal))
              Option.when(currType != NothingType)(idVal -> currType)
            }))
            val feedbackType =
              absInt.interpretUnderAssumptions(varEvol.induct, feedbackTypeAssumptions, None)(using currScope.getLocalValuesContextUnsafe.globalCtx)
                .getOrElse {
                  val (closedFormLowerBoundsFeedback, closedFormUpperBoundsFeedback) = inferBoundsFromLoopClosedFormAnalysis(varEvol, iterCntOpt, loopIdxVal, cnt => IntRangeType(1, cnt))
                  boundsToRange(
                    monotonicityLowerBounds ++ closedFormLowerBoundsFeedback,
                    monotonicityUpperBounds ++ closedFormUpperBoundsFeedback
                  )
                }
            val inCondType = meetJoin.computeJoin(inBodyType, feedbackType)
            condScope.saveSmartcast(inCondVal, inCondType)
            bodyScope.saveSmartcast(inCondVal, inBodyType)
            val afterLoopType = if canProveLoopEntered then feedbackType else inCondType
            deferredAfterLoopTypes.addOne(varDefScope, inCondVal, afterLoopType)
          }) orElse {
            val beforeLoopType = currScope.getCurrentTypeOf(beforeLoopVal)
            val tpe =
              currScope.getLocalValuesContextUnsafe
                .valueOf(varId)
                .asInstanceOf[KnownAndInitialized]
                .declarationTypeAnnotOpt
                .orElse(typeCandidatesStore.getCandidates(inCondVal).find { candidate =>
                  !Types.isExtreme(candidate) && subtypingCtx.isSubtype(beforeLoopType, candidate)(using CheckOnly)
                })
                .orElse(typeCandidatesStore.getRelativeCandidates(inCondVal).map { cand =>
                  meetJoin.computeJoin(bodyScope.getCurrentTypeOf(cand), beforeLoopType)
                }.find(!Types.isExtreme(_)))
                .getOrElse(discardPredicateIfOnlyEqualities(currScope.getCurrentTypeOf(beforeLoopVal).baseType))
            varDefScope.saveType(inCondVal, tpe)
            Some(())
          }
        }
        val closedFormsAssumptions = for {
          lvd@LoopVarData(varId, beforeLoopVal, inCondVal, bodyLastVal, varDefScope) <- sortedLoopVars
          rec <- lvd.variableEvolutionOpt
          closedForm <- rec.asClosedForm(loopIdxVal)
        } yield Equality(inCondVal, closedForm)
        typeScopeInstructions(condScope, branchInfo ++ BranchingInfo.ofAssumptions(closedFormsAssumptions))
        subtypingCtx.enforceIsSubtype(condScope.getCurrentTypeOf(condVal), BooleanType, s"loop condition must have type $BooleanType", loop.getPosition)
        val (infoIfCondTrue, infoIfCondFalse) = proxyStore.extractRawBranchingInfos(condVal, branchInfo, currScope)
        typeScopeInstructions(bodyScope, infoIfCondTrue ++ BranchingInfo.ofAssumptions(closedFormsAssumptions))
        deferredAfterLoopTypes.foreach(_.saveType(_, _))
        var checkTermination = true
        for (varData@LoopVarData(varId, beforeLoopVal, condVal, bodyLastVal, varDefScope) <- sortedLoopVars) {
          val typeAtEndOfBody = bodyScope.getCurrentTypeOf(bodyLastVal)
          val typeInCond = condScope.getCurrentTypeOf(condVal)
          lazy val msg = currScope.getLocalValuesContextUnsafe.valueOf(varId) match {
            case KnownAndInitialized(value, defScope, reassigStatus, Some(declTypeAnnot)) =>
              s"update of variable $varId in loop violate its type annotation $declTypeAnnot"
            case vqr =>
              val varDeclPosDescr = vqr.declInfoOpt match {
                case Some(pos: Position) => s" (on line ${pos.line})"
                case _ => ""
              }
              s"I could not find a type for variable $varId that stays valid for all iterations of the loop (I attempted with $typeInCond), please provide a type annotation at variable declaration" ++ varDeclPosDescr
          }
          checkTermination &= subtypingCtx.enforceIsSubtype(typeAtEndOfBody, typeInCond, msg, loop.getPosition)
          val beforeLoopType = currScope.getCurrentTypeOf(beforeLoopVal)
          val afterLoopType = meetJoin.computeJoin(beforeLoopType, typeAtEndOfBody)
          currScope.saveSmartcast(condVal, afterLoopType)
        }
        if (checkTermination && !condScope.hasExited && proxyStore.developNearest(condVal) != BoolConst(true) && solver.canProve(condVal)) {
          er.warn(s"loop cannot exit, if this is intended please make it explicit by using '${BoolConst(true)}' as the loop condition", loop.getPosition)
        }
        applyBranchInfo(currScope, infoIfCondFalse ++ BranchingInfo.ofAssumptions(closedFormsAssumptions), checkDeadCode = false)
        if (proxyStore.developNearest(condVal) == BoolConst(true)) {
          currScope.markHasExited()
          currScope.insertInstrDuringTraversal(Unreachable())
        }

      case disjunction@Disjunction(condVal, thenBr, elseBr, variables) =>
        val condType = currScope.getCurrentTypeOf(condVal)
        subtypingCtx.enforceIsSubtype(condType, BooleanType, s"condition must have type $BooleanType", disjunction.getPosition)
        val (infoIfCondTrue, infoIfCondFalse) = proxyStore.extractRawBranchingInfos(condVal, branchInfo, currScope)
        typeScopeInstructions(thenBr, infoIfCondTrue)
        typeScopeInstructions(elseBr, infoIfCondFalse)
        for (varData@DisjunctionVarData(varIdOpt, afterThenVal, afterElseVal, joinedVal) <- variables) {
          val afterThenValType = thenBr.getCurrentTypeOf(afterThenVal)
          val afterElseValType = elseBr.getCurrentTypeOf(afterElseVal)
          val joinType = {
            if elseBr.hasExited then afterThenValType
            else if thenBr.hasExited then afterElseValType
            else {
              given SubtypeCheckingMode = CheckOnly

              val candidates = typeCandidatesStore.getCandidates(joinedVal)
              candidates.find(_.isInstanceOf[TernaryType]) match {
                case Some(ternaryType: TernaryType)
                  if solver.canProveEquivalence(ternaryType.cond, condVal)
                    && subtypingCtx.isSubtype(afterThenVal, afterThenValType, ternaryType.left, thenBr)
                    && subtypingCtx.isSubtype(afterElseVal, afterElseValType, ternaryType.right, elseBr)
                => ternaryType
                case _ =>
                  val itVal = globalValuesCtx.itValue
                  ((dealiasingCtx.dealiasType(afterThenValType), dealiasingCtx.dealiasType(afterElseValType)) match {
                    case (afterThenRefType: RefinedType, afterElseRefType: RefinedType) =>
                      (afterThenRefType.asSetType, afterElseRefType.asSetType) match {
                        case (Some(thenSet), Some(elseSet))
                          if candidates.map(dealiasingCtx.dealiasType(_)).findInstance[RefinedType] { cand =>
                            cand.asSetType.exists { candSet =>
                              Set.from(thenSet ++ elseSet).subsetOf(candSet.toSet)
                            }
                          }.isDefined
                        => Some(RefinedType.ofSet(thenSet ++ elseSet))
                        case _ => None
                      }
                    case _ => None
                  }) getOrElse {
                    val selectedCandidateTypeOpt =
                      candidates.find(candType => subtypingCtx.isSubtype(afterThenVal, afterThenValType, candType, thenBr) && subtypingCtx.isSubtype(afterElseVal, afterElseValType, candType, elseBr))
                    val forwardCandidateType = meetJoin.computeJoinUsingVals(afterThenVal -> afterThenValType, afterElseVal -> afterElseValType)
                    selectedCandidateTypeOpt.filterNot(subtypingCtx.isSubtype(forwardCandidateType, _))
                      .getOrElse(forwardCandidateType)
                  }
              }
            }
          }
          currScope.saveType(joinedVal, joinType)
        }
        if (elseBr.hasExited) {
          // in that case, variables are remapped to their value in thenScope by the IRc generator
          applyBranchInfo(currScope, infoIfCondTrue)
          currScope.absorbSmartcastsEGraphFrom(thenBr)
        } else if (thenBr.hasExited) {
          // in that case, variables are remapped to their value in elseScope by the IR generator
          applyBranchInfo(currScope, infoIfCondFalse)
          currScope.absorbSmartcastsEGraphFrom(elseBr)
        }
        if (thenBr.hasExited && elseBr.hasExited) {
          currScope.markHasExited()
        }

      case twh@TryWithHandler(assigned, capability, body, effectId, typeArgsRaw, handlerParams, handler, bodyRes, handlerRes, variables, handlerName) =>
        reportImpurity("try blocks are not allowed in pure methods or closures", twh.getPosition)
        val instTypeArgs = typeArgsRaw.map(instantiateType(_, None, currScope, twh.getPosition))
        irModif {
          twh.typeArgs = instTypeArgs
        }
        body.saveType(capability, CapabilityType(NamedType(effectId, instTypeArgs, List.empty)))
        val bodyTryCtx = InTryBody(variables)
        typeScopeInstructions(body, branchInfo)(using bodyTryCtx)
        if (!body.hasExited) {
          val valsSnapshot = body.getLocalValuesContextUnsafe.valuesSnapshot(variables.map(_.varId))
          bodyTryCtx.sendSnapshot(valsSnapshot, body.getCurrentTypeOf)
        }
        val handlerHandlerCtx = resolutionCtx.resolveEffect(effectId) match {
          case Some(EffectSignature(_, effectTypeParams, effectParams, effectResumeType, _, _, _)) =>
            val typeSubst = effectTypeParams.map(_.tid).zip(instTypeArgs).toMap
            val valsSubst = mutable.Map.empty[IdValue, Formula]
            for {
              ((paramId, (paramTypeBeforeSubst, paramVal)), handlerParam) <- effectParams.zip(handlerParams)
            } {
              val paramTypeAfterSubst = paramTypeBeforeSubst.substitute(typeSubst, valsSubst)
              handler.saveType(handlerParam, paramTypeAfterSubst)
              valsSubst(paramVal) = handlerParam
            }
            HandlerContext.InHandler(effectResumeType.substitute(typeSubst, valsSubst))
          case None =>
            er.reportError(s"effect not found: $effectId", twh.getPosition)
            HandlerContext.NotInHandler
        }
        for (errorMsg <- errorMessagesForCapturedImpurities(handler, handlerParams.toSet, "effect handler")){
          er.reportError(errorMsg, handler.getPosition)
        }
        typeScopeInstructions(handler, branchInfo)(using tryCtx, handlerHandlerCtx)
        for (tvd@TryVarData(varId, reachingUnfiltered, joinedVal) <- variables) {
          val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
          val possibleJvmSlotSizes =
            reachingUnfiltered.map { (rv, _) =>
              tConv.kindFor(RuntimeTypes.dealiasedTypeOf(rv, currScope)).slotSize()
            }.filter(_ > 0).toSet
          // TODO maybe we can avoid checking this when the handler always resumes?
          if (possibleJvmSlotSizes.size > 1) {
            er.reportError(s"implementation restriction: variable $varId might reach the end of the try block with incompatible values on the JVM, please refactor the code", twh.getPosition)
          }
          // the value at the end of the body is the one added last to reaching, so it is the head
          val reachingFiltered = if handler.hasExited then reachingUnfiltered.take(1) else reachingUnfiltered
          val typesToJoin = reachingFiltered.map(_._2)
          for (tpe <- typesToJoin) {
            if (resolutionCtx.isCapabilityHoldingType(tpe)) {
              er.reportError(s"variable $varId might escape a capability outside try scope", twh.getPosition)
            }
          }
          val joinedType = meetJoin.computeJoin(typesToJoin)
          currScope.saveType(joinedVal, joinedType)
        }
        val bodyResType = body.getCurrentTypeOf(bodyRes)
        if (resolutionCtx.isCapabilityHoldingType(bodyResType)) {
          er.reportError("try result value might leak a capability outside try scope", twh.getPosition)
        }
        val tryType = meetJoin.computeJoin(bodyResType, handler.getCurrentTypeOf(handlerRes))
        currScope.saveType(assigned, tryType)

      case staticTypeAssert@StaticTypeAssert(value, rawType) =>
        val valueType = currScope.getCurrentTypeOf(value)
        val instantiatedType = instantiateType(rawType, None, currScope, staticTypeAssert.getPosition)
        irModif {
          staticTypeAssert.tpe = instantiatedType
        }
        subtypingCtx.enforceIsSubtypeExpAct(value, valueType, instantiatedType, "type ascription", currScope, staticTypeAssert.getPosition)
        currScope.saveSmartcast(value, rawType)

      case assignVal@AssignVal(assigned, src) =>
        val srcType = tryToApplyCandidates(src, currScope.getCurrentTypeOf(src), currScope, assignVal.getPosition)
        val assignedType = assigned match {
          case idVal: LocalIdValue =>
            currScope.getLocalValuesContextUnsafe.valueOf(idVal.id).declOpt match {
              case Some(decl) =>
                val isSubT = subtypingCtx.enforceIsSubtypeExpAct(src, srcType, decl.tpe, s"assignment to ${idVal.id}", currScope, assignVal.getPosition)
                if isSubT then srcType else decl.tpe
              case None => srcType
            }
          case _ => srcType
        }
        currScope.saveType(assigned, assignedType)
        saveEquality(assigned, src)

      case AssignIntConst(assigned, src) =>
        val cst = IntConst(src)
        currScope.saveType(assigned, applyTernariesAndSetCandidates(assigned, cst, IntRangeType.singletonInt(src)))
        saveEquality(assigned, cst)

      case AssignDoubleConst(assigned, src) =>
        currScope.saveType(assigned, applyCandidateIfTernary(assigned, DoubleType))
        saveEquality(assigned, DoubleConst(src))

      case AssignBoolConst(assigned, src) =>
        currScope.saveType(assigned, applyCandidateIfTernary(assigned, BooleanType))
        saveEquality(assigned, BoolConst(src))

      case AssignCharConst(assigned, src) =>
        val cst = CharConst(src)
        currScope.saveType(assigned, applyTernariesAndSetCandidates(assigned, cst, IntRangeType.singletonChar(src)))
        saveEquality(assigned, cst)

      case AssignStringConst(assigned, src) =>
        val cst = StringConst(src)
        currScope.saveType(assigned, applyTernariesAndSetCandidates(assigned, cst, mkTypeForStringLit(src)))
        saveEquality(assigned, cst)

      case mkArrayLit@MkArrayLiteral(assigned, elements) =>
        val types = elements.map(currScope.getCurrentTypeOf)
        val candidateElemTypeOpt =
          typeCandidatesStore.getCandidates(assigned)
            .map(_.baseType)
            .findInstance[NamedType](_.typeName == StdLib.arrayTypeId)
            .flatMap(_.typeArgs.headOption)
        val elemType =
          if types.isEmpty then candidateElemTypeOpt.getOrElse(NothingType)
          else if candidateElemTypeOpt.exists(cand => types.forall(subtypingCtx.isSubtype(_, cand)(using CheckOnly))) then candidateElemTypeOpt.get
          else types.reduceLeft(meetJoin.computeJoin(_, _))
        currScope.saveType(assigned, NamedType(arrayLTypeId, List(elemType), List(IntConst(elements.size))))

      case neg@NumNeg(assigned, operand) => assignTarget(assigned, currScope) {
        typeNumericNeg(operand, currScope, neg.getPosition)
      }

      case add@Add(assigned, lhs, rhs) => assignTarget(assigned, currScope) {
        typeNumericBinop(lhs, rhs, currScope, absInt.typePlusType, Operator.Plus, add.getPosition)
      }

      case sub@Sub(assigned, lhs, rhs) => assignTarget(assigned, currScope) {
        typeNumericBinop(lhs, rhs, currScope, absInt.typeMinusType, Operator.Minus, sub.getPosition)
      }

      case mul@Mul(assigned, lhs, rhs) => assignTarget(assigned, currScope) {
        typeNumericBinop(lhs, rhs, currScope, absInt.typeTimesType, Operator.Times, mul.getPosition)
      }

      case div@Div(assigned, lhs, rhs) => assignTarget(assigned, currScope) {
        typeNumericBinop(lhs, rhs, currScope, absInt.typeDivType, Operator.Div, div.getPosition)
      }

      case rem@Rem(assigned, lhs, rhs) => assignTarget(assigned, currScope) {
        typeNumericBinop(lhs, rhs, currScope, absInt.typeModuloType(Some(proxyStore.developDeep(rhs))), Operator.Modulo, rem.getPosition)
      }

      case neg@LogicNeg(assigned, operand) => assignTarget(assigned, currScope) {
        typeLogicalNeg(operand, currScope, neg.getPosition)
      }

      case and@And(assigned, lhs, rhs) => assignTarget(assigned, currScope) {
        typeLogicalBinop(lhs, rhs, currScope, Operator.And, and.getPosition)
      }

      case or@Or(assigned, lhs, rhs) => assignTarget(assigned, currScope) {
        typeLogicalBinop(lhs, rhs, currScope, Operator.Or, or.getPosition)
      }

      case leq@Leq(assigned, lhs, rhs) => assignTarget(assigned, currScope) {
        typeComparisonBinop(lhs, rhs, currScope, Operator.LessThan, leq.getPosition)
      }

      case lt@Lt(assigned, lhs, rhs) => assignTarget(assigned, currScope) {
        typeComparisonBinop(lhs, rhs, currScope, Operator.LessThan, lt.getPosition)
      }

      case Equal(assigned, lhs, rhs) =>
        currScope.saveType(assigned, BooleanType)

      case RefEqual(assigned, lhs, rhs) =>
        currScope.saveType(assigned, BooleanType)
        if (Erasure.compiledToPrimitive(currScope.getCurrentTypeOf(lhs)) || Erasure.compiledToPrimitive(currScope.getCurrentTypeOf(rhs))) {
          er.reportError(s"cannot compare primitive types using ${Operator.RefEquality}", instr.getPosition)
        }

      case invk@InvokeFunc(assigned, receiver, func, typeArgsRaw, args, valuesSnapshot) =>
        if ((receiver :: args).exists(currScope.getCurrentTypeOf(_).isInstanceOf[CapabilityType])) {
          tryCtx.sendSnapshot(valuesSnapshot, currScope.getCurrentTypeOf)
        }
        val instTypeArgs = typeArgsRaw.map(instantiateType(_, None, currScope, invk.getPosition))
        val (returnTypeRaw, instRecTypeArgs, instFunTypeArgs) = resolveFunSigAndCheckArgs(receiver, func, instTypeArgs, args, currScope, typeCandidatesStore.getCandidates(assigned), invk.getPosition)
        irModif {
          invk.typeArgs = instFunTypeArgs
        }
        val returnType =
          if func.isProvablyPure
          then proxyStore.developDeepOpt(assigned).flatMap(currScope.smartcastFor).getOrElse(returnTypeRaw)
          else returnTypeRaw
        currScope.saveType(assigned, returnType)
        tryToResolveTypeVarsUsingCandidates(assigned, returnType)
        if (func.isResolved) {
          if (StdLib.isFunc(StdLib.indexedTypeId, sizeFunId, 0)(func.getFunSigUnsafe)) {
            er.reportError(s"implementation restriction: method ${StdLib.indexedTypeId}::${sizeFunId} is not callable", invk.getPosition)
          }
          makeDeductionsIfNothing(returnType, currScope)
        }

      case invokeEffect@InvokeEffect(assigned, capability, args, valuesSnapshot) =>
        reportImpurity("effect invocations are not allowed in pure methods or closures", invokeEffect.getPosition)
        tryCtx.sendSnapshot(valuesSnapshot, currScope.getCurrentTypeOf)
        currScope.getCurrentTypeOf(capability) match {
          case CapabilityType(NamedType(tid, typeArgs, Nil)) if resolutionCtx.isEffect(tid) =>
            val EffectSignature(effectName, typeParams, params, resumeTypeBeforeSubst, _, _, _) = resolutionCtx.resolveEffect(tid).get
            val typeArgsSubst = typeParams.map(_.tid).zip(typeArgs).toMap
            val paramsValsAndSubstTypes = params.values.map((tpe, idVal) => (Some(idVal), tpe.substitute(typeArgsSubst, Map.empty)))
            val argsValsAndTypes = args.map(arg => Some(arg) -> currScope.getCurrentTypeOf(arg))
            val valsSubst = checkArgumentsList(paramsValsAndSubstTypes, argsValsAndTypes, "effect invocation", currScope, invokeEffect.getPosition)
            val resumeTypeAfterSubst = resumeTypeBeforeSubst.substitute(typeArgsSubst, valsSubst)
            currScope.saveType(assigned, resumeTypeAfterSubst)
            tryToResolveTypeVarsUsingCandidates(assigned, resumeTypeAfterSubst)
            makeDeductionsIfNothing(resumeTypeAfterSubst, currScope)
          case _ =>
            er.reportError(s"illegal ${Keyword.Do} expression: invoked value is not a capability or is malformed", invokeEffect.getPosition)
        }

      case invkClosure@InvokeClosure(assigned, callee, closureTypingTarget, args) =>
        val calleeType = currScope.getCurrentTypeOf(callee)
        val argsValsAndTypes = args.map(arg => Some(arg) -> currScope.getCurrentTypeOf(arg))
        val tpe = typeClosureCall(callee, calleeType, closureTypingTarget, argsValsAndTypes, currScope, invkClosure.getPosition)
        currScope.saveType(assigned, tpe)
        tryToResolveTypeVarsUsingCandidates(assigned, tpe)
        if (closureTypingTarget.isResolved) {
          makeDeductionsIfNothing(tpe, currScope)
        }

      case fr@FieldRead(assigned, owner, field) =>
        val ownerType = currScope.getCurrentTypeOf(owner)
        val tpe = resolveFieldAccess(owner, ownerType, field, currScope, isWrite = false, fr.getPosition)
        currScope.saveType(assigned, proxyStore.developDeepOpt(assigned).flatMap(currScope.smartcastFor).getOrElse(tpe))

      case fw@FieldWrite(owner, fieldResolTarget, rhs) =>
        val ownerType = currScope.getCurrentTypeOf(owner)
        val fieldTypeRaw = resolveFieldAccess(owner, ownerType, fieldResolTarget, currScope, isWrite = true, fw.getPosition)
        val fieldTypeSubst = fieldResolTarget.getReceiverSigOpt match {
          case Some(recSig) => fieldTypeRaw.substitute(Map.empty, Map(recSig.sigScope.getLocalValuesContextUnsafe.getThisValue.get -> owner))
          case None => fieldTypeRaw
        }
        val rhsType = currScope.getCurrentTypeOf(rhs)
        tryToResolveTypeVars(fieldTypeSubst, rhsType)
        subtypingCtx.enforceIsSubtypeExpAct(rhs, rhsType, fieldTypeSubst, s"assignment to field ${fieldResolTarget.fieldId}", currScope, fw.getPosition)

      case heapVarRd@HeapVarRead(assigned, heapVar) =>
        val tpe = heapVarsTypeStore.getTypeUnsafe(heapVar)
        currScope.saveType(assigned, tpe)
        reportImpurity(s"illegal read access to impure closure-captured variable $heapVar in a pure method or closure", heapVarRd.getPosition)

      case heapVarWr@HeapVarWrite(heapVar, newValue) =>
        if (!heapVarsTypeStore.contains(heapVar)) {
          heapVar.getAnnotTypeOpt.foreach { annot =>
            if (resolutionCtx.isCapabilityHoldingType(annot)) {
              er.reportError(s"captured variable $heapVar cannot have capability type $annot", heapVarWr.getPosition)
            }
            heapVarsTypeStore.saveType(heapVar, annot)
          }
        }
        val newValType = currScope.getCurrentTypeOf(newValue)
        heapVarsTypeStore.getType(heapVar) match {
          case Some(expType) =>
            subtypingCtx.enforceIsSubtypeExpAct(newValue, newValType, expType, "heap-allocated variable assignment", currScope, heapVarWr.getPosition)
          case None =>
            val heapVarType = discardPredicateIfOnlyEqualities(newValType)
            if (resolutionCtx.isCapabilityHoldingType(heapVarType)) {
              er.reportError(s"type of captured variable $heapVar has been resolved to $heapVarType", heapVarWr.getPosition)
            }
            heapVarsTypeStore.saveType(heapVar, heapVarType)
        }
        reportImpurity(s"illegal write access to impure closure-captured variable $heapVar in a pure method or closure", heapVarWr.getPosition)

      case mkHeapVar@MkHeapVar(assigned) =>
        // defer typing to first write
        ()

      case mkClosure@MkClosure(assigned, params, body, uniqueRetOpt, isPure, closureTypeName) =>
        val id = NormalFunOrVarId(assigned match {
          case assigned: NamedIdValue => IRLevelFormulaPrinter.prettyprint(assigned)
          case assigned: IntermediateIdValue => assigned.toString
        })
        val resultTypeVar = typeVarsCtx.newTypeVariable(id, None, None, typeParamsCtx, body.getPosition)
        val paramTypesB = List.newBuilder[Type]
        for ((paramVal, paramType) <- params) {
          body.saveType(paramVal, paramType)
          paramTypesB.addOne(paramType)
        }
        uniqueRetOpt.foreach { uniqueRet =>
          val closureSummary = proxyStore.developDeep(uniqueRet, bypassPurityChecks = true, acceptPhis = true)
          val tpe = this.copyNotAllowedToWriteToIR.typeFormula(closureSummary, body, None, suspendReporting = true).withTypeVarsExpanded
          if (!Types.isExtreme(tpe)) {
            resultTypeVar.setResolutionCandidate(tpe)
          }
        }
        currScope.saveType(assigned, ClosureType(paramTypesB.result(), resultTypeVar, isPure))
        closuresCollectorOpt match {
          case Some(closuresCollector) =>
            closuresCollector.enqueue(assigned, ClosureInfo(params, body, resultTypeVar, branchInfo, isPure, typeParamsCtx))
            if (currEnvirExposesImplemOutsideClass) {
              er.reportError(s"closure definition is not allowed in a ${FuncVisibility.Public} method with @${Keyword.Public} body", mkClosure.getPosition)
            }
          case None =>
            er.reportError("closure definition is not allowed in this position", mkClosure.getPosition)
        }

      case tt@TypeTest(assigned, testedValue, testedTypeId) =>
        checkDowncast(testedValue, testedTypeId, currScope, tt.getPosition)
        currScope.saveType(assigned, BooleanType)

      case cast@Cast(inValue, target) =>
        checkDowncast(inValue, target, currScope, cast.getPosition).foreach { assertedType =>
          currScope.saveSmartcast(inValue, assertedType)
          proxyStore.developDeepOpt(inValue).foreach { proxy =>
            currScope.saveSmartcast(proxy, assertedType)
          }
        }

      case hybridCast@HybridCast(inValue) =>
        given SubtypeCheckingMode = CheckOnly

        val preType = dealiasingCtx.dealiasType(currScope.getCurrentTypeOf(inValue)).withTypeVarsExpanded
        val targetTypeOpt = typeCandidatesStore.getCandidates(inValue).headOption.map(h => dealiasingCtx.dealiasType(h.withTypeVarsExpanded).withTypeVarsExpanded)

        def mkNonNullAssertion(nullatedType: Type, targetType: Type): Unit = {
          if (subtypingCtx.isSubtype(NullType, targetType)) {
            er.warn(s"!! was interpreted as a non-null assertion, but its target type $targetType is nullable as well", hybridCast.getPosition)
          }
          if (solver.canProveEquivalence(inValue, globalValuesCtx.nullVal)) {
            er.warn(s"!! will always fail: ${proxyStore.developNearest(inValue)} is null", hybridCast.getPosition)
          }
          irModif {
            hybridCast.setMode(AssertNonNull(nullatedType))
          }
          currScope.saveSmartcast(inValue, nullatedType)
        }

        (preType, targetTypeOpt) match {
          case (preType@NullableType(nullatedType), Some(targetType)) if subtypingCtx.isSubtype(nullatedType, targetType) =>
            mkNonNullAssertion(nullatedType, targetType)
          case (preType@NullableType(nullatedType), None) =>
            mkNonNullAssertion(nullatedType, nullatedType)
          case (preType, Some(targetType)) if subtypingCtx.isSubtype(preType, targetType) =>
            er.reportError(s"illegal use of !!: I did not find any predicate to enforce", hybridCast.getPosition)
          case (preType, Some(targetType)) =>
            val RefinedType(inBase, inPred) = preType.asRefinedType.flattenedRefinement
            val RefinedType(targetBase, targetPredRaw) = targetType.asRefinedType.flattenedRefinement
            val targetPredSubst = targetPredRaw.substitute(itValue, inValue)
            val assertion = simplifyBool(proxyStore.developNearest(targetPredSubst))
            if (subtypingCtx.isSubtype(inBase, targetBase)) {
              if (solver.canDisprove(assertion)) {
                er.warn(s"!! will always fail: it asserts ${SourceLevelFormulaPrinter.prettyprint(assertion)}, which is always false", hybridCast.getPosition)
              }
              val (irAssertion, resultVal) = convertFormulaToIR(assertion, currScope, proxyStore, hybridCast.getAstNodeOpt, ResolTargetsHandlingMode.Copy)(typeInstr(_, currScope, branchInfo))
              irAssertion.find {
                case InvokeFunc(assigned, receiver, func, typeArgs, args, valuesSnapshot) =>
                  func.getFunSigOpt.exists(StdLib.isFunc(StdLib.indexedTypeId, sizeFunId, 0))
                case _ => false
              } match {
                case Some(_) =>
                  er.reportError(s"implementation restriction: !! cannot be used because it involves a call to non-callable method ${StdLib.indexedTypeId}::${sizeFunId}", hybridCast.getPosition)
                case None =>
                  targetBase match {
                    case NamedType(StdLib.arrayTypeId, _, _) =>
                      er.reportError(s"!!'s target has been resolved to an array type, which is forbidden", hybridCast.getPosition)
                    case _ => ()
                  }
                  irModif {
                    hybridCast.setMode(AssertPredicate(assertion, irAssertion, resultVal))
                  }
              }
              currScope.saveSmartcast(inValue, targetType)
            } else {
              er.reportError(s"!! is not sufficient to cast $inBase to $targetBase", hybridCast.getPosition)
            }
          case (preType, None) =>
            er.reportError("!!'s target type could not be resolved, please provide a type annotation", hybridCast.getPosition)
        }

      case conv@Conversion(assigned, inValue, targetType) =>
        val inValTypeBase = requireNonNullable(currScope.getCurrentTypeOf(inValue), "converted value", conv.getPosition).baseType
        TypeConversion.conversionFor(inValTypeBase, targetType) match {
          case _ if inValTypeBase == targetType =>
            conv.resolveTypeConversion(None)
          case someConv@Some(_) =>
            currScope.saveType(assigned, targetType)
            conv.resolveTypeConversion(someConv)
          case _ =>
            er.reportError(s"impossible conversion: $inValTypeBase to $targetType", conv.getPosition)
        }

      case ret@Return(retVal) =>
        handlerCtx match {
          case HandlerContext.InHandler(expectedResumeType) =>
            er.reportError(s"${Keyword.Return} is not allowed in an effect handler", ret.getPosition)
          case HandlerContext.NotInHandler => ()
        }
        executionEnvirOpt match {
          case Some(executionEnvir) =>
            val unitVal = currScope.getLocalValuesContextUnsafe.globalCtx.unitVal
            if (executionEnvir.expectedResultType == UnitType && proxyStore.developDeep(retVal) != unitVal) {
              er.warn(s"returned value has no effect, since return type is $UnitType", ret.getPosition)
            }
            val retValType = currScope.getCurrentTypeOf(retVal)
            subtypingCtx.enforceIsSubtypeExpAct(retVal, retValType, executionEnvir.expectedResultType, "return value", currScope, ret.getPosition)
          case None =>
            er.reportError("unexpected return in this position", ret.getPosition)
        }
        currScope.markHasExited()

      case resume@Resume(resumeVal) =>
        handlerCtx match {
          case InHandler(expectedResumeType) =>
            val resumeValType = currScope.getCurrentTypeOf(resumeVal)
            subtypingCtx.enforceIsSubtypeExpAct(resumeVal, resumeValType, expectedResumeType, "resumption value", currScope, resume.getPosition)
          case NotInHandler =>
            er.reportError("cannot resume: not in an effect handler", resume.getPosition)
        }
        currScope.markHasExited()

      case panic@Panic(msg) =>
        val msgType = currScope.getCurrentTypeOf(msg)
        subtypingCtx.enforceIsSubtype(msgType, stringType, s"panic message should have type $stringType", panic.getPosition)
        currScope.markHasExited()

      case localDecl@LocalDecl(localId, tpe) =>
        irModif {
          localDecl.tpe = instantiateType(tpe, None, currScope, localDecl.getPosition)
        }

      case scope: Scope =>
        typeScopeInstructions(scope, BranchingInfo.empty)
    }
  }

  private def discardPredicateIfOnlyEqualities(tpe: Type): Type = {
    val dealType = dealiasingCtx.dealiasType(tpe)
    if dealType.asRefinedType.predicateAsSetOfConjuncts.forall(_.isInstanceOf[Equality])
    then dealType.baseTypeAssumingNoAlias
    else tpe
  }

  private def removeIrrelevantVarEvolutions(currScope: Scope, unsortedLoopVars: List[LoopVarData])(using TypeParamsContext): Unit = {
    for (lvd@LoopVarData(varId, beforeLoopVal, inCondVal, bodyLastVal, varDefScope) <- unsortedLoopVars) {
      if (!subtypingCtx.isSubtype(currScope.getCurrentTypeOf(beforeLoopVal), IntType)(using CheckOnly) || lvd.variableEvolutionOpt.exists { evol =>
        evol.bases.exists(dependsOnDoubleVal(_, currScope)) || dependsOnDoubleVal(evol.induct, currScope)
      }) {
        lvd.variableEvolutionOpt = None
      }
    }
  }

  private def dependsOnDoubleVal(formula: Formula, currScope: Scope)(using TypeParamsContext): Boolean = boundary {
    formula.traversePreOrder {
      case DoubleConst(_) => boundary.break(true)
      case idVal: IdValue if currScope.getCurrentTypeOf(idVal).baseType == DoubleType => boundary.break(true)
      case _ => ()
    }
    false
  }

  private def inferBoundsFromLoopClosedFormAnalysis(varEvol: VariableEvolution, iterCntOpt: Option[Formula], loopIdxVal: IdValue, mkRangeFromIterCnt: Formula => IntRangeType)
                                                   (using TypeParamsContext): (Iterable[Formula], Iterable[Formula]) =
    (for {
      iterCnt <- iterCntOpt
      closedForm <- varEvol.asClosedForm(loopIdxVal)
      absIntRes <- absInt.interpretUnderAssumptions(closedForm, Map(loopIdxVal -> mkRangeFromIterCnt(iterCnt)), None)
    } yield absIntRes) match {
      case Some(IntRangeType(lowerBoundOpt, upperBoundOpt)) => (lowerBoundOpt, upperBoundOpt)
      case Some(IntersectionType(types)) => types.asIterableOfType[IntRangeType] match {
        case Some(ranges) => (ranges.flatMap(_.lowerBoundOpt), ranges.flatMap(_.upperBoundOpt))
        case None => (List.empty, List.empty)
      }
      case _ => (List.empty, List.empty)
    }

  private def inferIterationsCnt(condConjunct: Formula, loopVars: List[LoopVarData], loopIdxVal: IdValue): Option[Formula] = boundary {
    import FormulasDsl.*

    def applyMeasure(measure: Formula): Option[Formula] = {
      val terms = linearize(measure)
      if (terms.findUnique(_._1.idValsDependencies.contains(loopIdxVal)).exists(_._1 == loopIdxVal)) {
        val loopVarIdxCoef = terms.apply(loopIdxVal)
        val otherTerms = terms - loopIdxVal
        Option.when(otherTerms.forall((t, coef) => coef % loopVarIdxCoef == 0)) {
          val otherTermsScaled = otherTerms.mapVals(_ / -loopVarIdxCoef)
          if otherTermsScaled.isEmpty then IntConst(0)
          else {
            val rawIterCnt = otherTermsScaled.map((t, coef) => Times(t, IntConst(coef))).reduceLeft[Formula](Plus(_, _))
            simplifyFormula(proxyStore.developDeep(rawIterCnt))
          }
        }
      } else None
    }

    val closedFormsSubst = loopVars.map(ldv => ldv.inCondVal -> ldv.variableEvolutionOpt.flatMap(_.asClosedForm(loopIdxVal))).toMap[IdValue, Option[Formula]]
    val pf: PartialFunction[Formula, Formula] = {
      case currVal: IdValue => closedFormsSubst.get(currVal) match {
        case Some(Some(closedForm)) => closedForm
        case Some(None) =>
          boundary.break(None)
        case None => currVal
      }
    }
    val condConjunctWithClosedForms = condConjunct.applyRecursively(pf)
    condConjunctWithClosedForms match {
      case LessOrEq(lhs, rhs) => applyMeasure(rhs - lhs + 1)
      case LessThan(lhs, rhs) => applyMeasure(rhs - lhs)
      case _ => None
    }
  }

  private def applyTernariesAndSetCandidates(assigned: IdValue, srcVal: ConstFormula, regularType: Type)(using TypeParamsContext): Type =
    applyCandidateIfTernary(assigned, applyCandidateIfMatchingSet(assigned, srcVal, regularType))

  private def applyCandidateIfTernary(assigned: IdValue, regularType: Type)(using TypeParamsContext): Type =
    typeCandidatesStore.getCandidates(assigned).find(_.isInstanceOf[TernaryType]) match {
      case Some(tCand: TernaryType) if subtypingCtx.isSubtype(regularType, tCand)(using CheckOnly) => tCand
      case _ => regularType
    }

  private def applyCandidateIfMatchingSet(assigned: IdValue, srcVal: ConstFormula, regularType: Type): Type = {
    val itVal = globalValuesCtx.itValue
    val dealiasedCandidates = typeCandidatesStore.getCandidates(assigned).map(dealiasingCtx.dealiasType(_))
    dealiasedCandidates.findInstance[RefinedType](_.asSetType.exists(_.toSet.contains(srcVal))) match {
      case Some(_) => RefinedType.ofSet(List(srcVal))
      case None => regularType
    }
  }

  private def tryToApplyCandidates(srcVal: IdValue, regularType: Type, currScope: Scope, posOpt: Option[Position])(using TypeParamsContext): Type = {
    val validatedCandidates = typeCandidatesStore.getCandidates(srcVal).toList.filter(subtypingCtx.canProveHasType(srcVal, regularType, _, currScope))
    if validatedCandidates.isEmpty then regularType
    else IntersectionType(SeqSet(regularType +: validatedCandidates))
  }

  private def tryToResolveTypeVarsUsingCandidates(value: IdValue, tpe: Type)(using TypeParamsContext): Unit = {
    for (cand <- typeCandidatesStore.getCandidates(value)) {
      tryToResolveTypeVars(cand, tpe)(using tvResolMode = TypeVarsResolMode.ParamsAndArgs)
    }
  }

  def typeFormula(formula: Formula, currScope: Scope, posOpt: Option[Position], suspendReporting: Boolean = false)
                 (using typeParamsCtx: TypeParamsContext): Type = er.withReportingSuspendedIf(suspendReporting) {
    val tpe = currScope.smartcastFor(formula).getOrElse {
      val rawType = formula match {
        case value: IdValue => currScope.getCurrentTypeOf(value)
        case IntConst(value) => IntRangeType.singletonInt(value)
        case DoubleConst(value) => DoubleType
        case BoolConst(value) => BooleanType
        case CharConst(value) => IntRangeType.singletonChar(value)
        case StringConst(value) => mkTypeForStringLit(value)
        case sel@Select(owner, field) if field.isResolved =>
          field.getInstantiatedTypeUnsafe
        case sel@Select(owner, field) if field.isNotResolvedYet =>
          val ownerType = typeFormula(owner, currScope, posOpt)
          val tpe = resolveFieldAccess(owner, ownerType, field, currScope, isWrite = false, posOpt)
          currScope.smartcastFor(sel).getOrElse(tpe)
        case Select(owner, field) =>
          assert(field.isUnresolvable)
          NothingType
        case FunCall(receiver, func, typeArgs, args) if func.isResolved => func.getInstantiatedReturnTypeUnsafe
        case call@FunCall(receiver, func, typeArgs, args) if func.isNotResolvedYet =>
          val (tpe, receiverTypeArgsInst, funTypeArgsInst) = resolveFunSigAndCheckArgs(receiver, func, typeArgs, args, currScope, List.empty, posOpt)
          if (funTypeArgsInst.nonEmpty) {
            irModif {
              call.typeArgs = funTypeArgsInst
            }
          }
          tpe
        case FunCall(receiver, func, typeArgs, args) =>
          assert(func.isUnresolvable)
          NothingType
        case ClosureCall(callee, closureTypingTarget, args) if closureTypingTarget.isResolved => closureTypingTarget.getTypeUnsafe.result
        case ClosureCall(callee, closureTypingTarget, args) if closureTypingTarget.isNotResolvedYet =>
          val calleeType = typeFormula(callee, currScope, posOpt)
          val argsWithTypes = args.map(arg => Some(arg) -> typeFormula(arg, currScope, posOpt))
          typeClosureCall(callee, calleeType, closureTypingTarget, argsWithTypes, currScope, posOpt)
        case ClosureCall(callee, closureTypingTarget, args) =>
          assert(closureTypingTarget.isUnresolvable)
          NothingType
        case PureClosureValue(params, body, closureVal) =>
          // TODO check that this is safe
          currScope.getCurrentTypeOf(closureVal)
        case Plus(lhs, rhs) =>
          typeNumericBinop(lhs, rhs, currScope, absInt.typePlusType, Operator.Plus, posOpt)
        case Neg(operand) =>
          typeNumericNeg(operand, currScope, posOpt)
        case Times(lhs, rhs) =>
          typeNumericBinop(lhs, rhs, currScope, absInt.typeTimesType, Operator.Times, posOpt)
        case DivBy(lhs, rhs) =>
          typeNumericBinop(lhs, rhs, currScope, absInt.typeDivType, Operator.Div, posOpt)
        case Modulo(lhs, rhs) =>
          typeNumericBinop(lhs, rhs, currScope, absInt.typeModuloType(Some(rhs)), Operator.Modulo, posOpt)
        case LogicalAnd(lhs, rhs) =>
          typeLogicalBinop(lhs, rhs, currScope, Operator.And, posOpt)
        case LogicalOr(lhs, rhs) =>
          typeLogicalBinop(lhs, rhs, currScope, Operator.Or, posOpt)
        case LogicalNot(operand) =>
          typeLogicalNeg(operand, currScope, posOpt)
        case LessOrEq(lhs, rhs) =>
          typeComparisonBinop(lhs, rhs, currScope, Operator.LessOrEq, posOpt)
        case LessThan(lhs, rhs) =>
          typeComparisonBinop(lhs, rhs, currScope, Operator.LessThan, posOpt)
        case Equality(lhs, rhs) =>
          typeFormula(lhs, currScope, posOpt)
          typeFormula(rhs, currScope, posOpt)
          BooleanType
        case RefEquality(lhs, rhs) =>
          typeFormula(lhs, currScope, posOpt)
          typeFormula(rhs, currScope, posOpt)
          BooleanType
        case TypePredicate(subject, tpe) =>
          checkDowncast(subject, tpe, currScope, posOpt)
          BooleanType
        case Phi(terms) =>
          meetJoin.computeJoin(terms.map(typeFormula(_, currScope, posOpt, suspendReporting)))
        case WrappedScope(resVal, wrappedScope) =>
          typeScopeInstructions(wrappedScope, BranchingInfo.empty)(using NotInTryBody, NotInHandler)
          typeFormula(resVal, currScope, posOpt, suspendReporting)
      }
      rawType.withDependenciesTransformed(proxyStore.developNearest(_))
    }
    if (formula.isPure) {
      solver.takeType(formula, tpe)
    }
    tpe
  }

  private def mkTypeForStringLit(stringLit: String)(using TypeParamsContext, SubtypingContext): Type =
    NamedType(stringLTypeId, List.empty, List(IntConst(stringLit.length)))

  private def detectTypeForSmartcast(formula: Formula, scope: Scope)(using TypeParamsContext): Option[Type] = formula match {
    case value: IdValue =>
      Some(scope.getCurrentTypeOf(value))
    case Select(owner, field) =>
      if (field.isResolved) {
        Some(field.getInstantiatedTypeUnsafe)
      } else None
    case funCall@FunCall(receiver, func, typeArgsRaw, args) =>
      if (func.isResolved) {
        Some(func.getInstantiatedReturnTypeUnsafe)
      } else None
    case ClosureCall(callee, closureTypingTarget, args) =>
      detectTypeForSmartcast(callee, scope) match {
        case Some(ClosureType(params, result, enforcedPure)) => Some(result)
        case _ => None
      }
    case _ => None
  }

  private def boundsToRange(lbs: Iterable[Formula], ubs: Iterable[Formula]): IntRangeType = {
    val lowerBounds = solver.discardNonMins(lbs)
    val upperBounds = solver.discardNonMaxs(ubs)
    val lb = Option.when(lowerBounds.size == 1)(lowerBounds.head)
    val ub = Option.when(upperBounds.size == 1)(upperBounds.head)
    IntRangeType(lb, ub)
  }

  private def sortLoopVarsAccordingToDependencies(vars: List[LoopVarData]): List[LoopVarData] = {
    val gb = Graph.Builder[IdValue]()
    val backB = Map.newBuilder[IdValue, LoopVarData]
    for (loopVar@LoopVarData(varId, beforeLoopVal, inCondVal, bodyLastVal, varDefScope) <- vars) {
      backB.addOne(inCondVal, loopVar)
      gb.addVertex(inCondVal)
      loopVar.variableEvolutionOpt.foreach { case VariableEvolution(bases, induct, inductVal, initIsSingleBase) =>
        assert(inductVal == inCondVal)
        gb.addDescendants(inductVal, induct.idValsDependencies)
      }
    }
    val back = backB.result()
    gb.build().topologicalSort().distinct.flatMap(back.get).reverse
  }

  private def assignTarget(assigned: IdValue, currScope: Scope)
                          (tpe: Type)
                          (using TypeParamsContext): Unit = {
    currScope.saveType(assigned, applyCandidateIfTernary(assigned, tpe))
  }

  private def typeNumericBinop(lhs: Formula, rhs: Formula, currScope: Scope,
                               absIntFunc: (Type, Type) => Option[Type],
                               op: Operator, posOpt: Option[Position])
                              (using TypeParamsContext): Type = {
    val lhsType = dealiasingCtx.dealiasType(typeFormula(lhs, currScope, posOpt)).withTypeVarsExpanded
    val rhsType = dealiasingCtx.dealiasType(typeFormula(rhs, currScope, posOpt)).withTypeVarsExpanded
    val isDivOperator = op == Operator.Div || op == Operator.Modulo
    val mayBeDivByZero =
      isDivOperator && subtypingCtx.isSubtype(lhsType, IntType)(using CheckOnly) && subtypingCtx.isSubtype(rhsType, IntType)(using CheckOnly)
        && !solver.canDisprove(Equality(rhs, IntConst(0)))
    if (mayBeDivByZero) {
      val rhsDescr = proxyStore.developNearest(rhs) match {
        case _: IntermediateIdValue => ""
        case f => s" $f"
      }
      er.reportError(s"I cannot prove that right-hand side$rhsDescr of operator '$op' cannot be zero", posOpt)
    }
    absIntFunc(formatForAbsInt(lhsType.withTypeVarsExpanded), formatForAbsInt(rhsType.withTypeVarsExpanded)) match {
      case Some(tpe) => tpe
      case None =>
        er.reportError(s"no operator $op found for types $lhsType and $rhsType", posOpt)
        NothingType
    }
  }

  private def typeLogicalBinop(lhs: Formula, rhs: Formula, currScope: Scope, op: Operator, posOpt: Option[Position])
                              (using TypeParamsContext): Type = {
    val lhsType = dealiasingCtx.dealiasType(typeFormula(lhs, currScope, posOpt)).withTypeVarsExpanded
    subtypingCtx.enforceIsSubtypeExpAct(lhsType, BooleanType, s"operand of $op", posOpt)
    val rhsType = dealiasingCtx.dealiasType(typeFormula(rhs, currScope, posOpt)).withTypeVarsExpanded
    subtypingCtx.enforceIsSubtypeExpAct(rhsType, BooleanType, s"operand of $op", posOpt)
    BooleanType
  }

  private def typeComparisonBinop(lhs: Formula, rhs: Formula, currScope: Scope, op: Operator, posOpt: Option[Position])
                                 (using TypeParamsContext): Type = {
    // TODO warning if result is known (true or false)?
    val lhsType = dealiasingCtx.dealiasType(typeFormula(lhs, currScope, posOpt)).withTypeVarsExpanded
    val rhsType = dealiasingCtx.dealiasType(typeFormula(rhs, currScope, posOpt)).withTypeVarsExpanded

    given SubtypeCheckingMode = CheckOnly

    if (!subtypingCtx.isSubtype(lhs, lhsType, DoubleType, currScope) || !subtypingCtx.isSubtype(rhs, rhsType, DoubleType, currScope)) {
      er.reportError(s"no operator $op found for types $lhsType and $rhsType", posOpt)
    }
    BooleanType
  }

  private def typeNumericNeg(operand: Formula, currScope: Scope, posOpt: Option[Position])
                            (using TypeParamsContext): Type = {
    val operandType = dealiasingCtx.dealiasType(typeFormula(operand, currScope, posOpt)).withTypeVarsExpanded
    val negatedType = absInt.unaryNegType(formatForAbsInt(operandType.withTypeVarsExpanded)) match {
      case Some(negType) => negType
      case None =>
        er.reportError(s"no unary operator ${Operator.Modulo} found for operand type $operandType", posOpt)
        NothingType
    }
    negatedType
  }

  private def typeLogicalNeg(operand: Formula, currScope: Scope, posOpt: Option[Position])
                            (using TypeParamsContext): Type = {
    val operandType = dealiasingCtx.dealiasType(typeFormula(operand, currScope, posOpt)).withTypeVarsExpanded
    subtypingCtx.enforceIsSubtypeExpAct(operandType, BooleanType, "negation operand", posOpt)
    BooleanType
  }

  private def formatForAbsInt(tpe: Type)(using TypeParamsContext): Type = typeSimplifier.simplifyType(tpe) match {
    case refT@RefinedType(baseType, predicate) =>
      formatForAbsInt(baseType) match {
        case range: IntRangeType => range
        case _ if refT.asNegSetType.isDefined => refT
        case other => other
      }
    case intersection@IntersectionType(types) =>
      types.find(_.isInstanceOf[IntRangeType]).getOrElse(intersection)
    case StdLib.charType => IntType
    case tpe => tpe
  }

  private def checkDowncast(subject: Formula, tid: TypeIdentifier, currScope: Scope, posOpt: Option[Position])
                           (using TypeParamsContext): Option[Type] = {
    val subjectType = typeFormula(subject, currScope, posOpt).withTypeVarsExpanded
    subtypingCtx.checkDowncastTarget(subjectType, tid, acceptTypeParamTarget = false) match {
      case DowncastTargetCheckResult.CanDowncast(tpe) => Some(tpe)
      case DowncastTargetCheckResult.CannotDowncast(reason) =>
        er.reportError(s"$tid is not a valid downcast target for type $subjectType", posOpt)
        None
    }
  }

  def instantiateType(tpe: Type, ambientVarianceOpt: Option[Variance], currScope: Scope, posOpt: Option[Position])
                     (using tParamsCtx: TypeParamsContext): Type = tpe match {
    case primitiveType: PrimitiveType => primitiveType
    case namedType: NamedType => instantiateNamedType(namedType, ambientVarianceOpt, currScope, posOpt, subTIfInSuperTPos = None)
    case ClosureType(paramTypesRaw, resultTypeRaw, enforcedPure) =>
      val paramTypesInst = for paramType <- paramTypesRaw yield {
        instantiateType(paramType, ambientVarianceOpt.map(_ * Contravariant), currScope, posOpt)
      }
      val resultTypeInst = instantiateType(resultTypeRaw, ambientVarianceOpt.map(_ * Covariant), currScope, posOpt)
      ClosureType(paramTypesInst, resultTypeInst, enforcedPure)
    case CapabilityType(effectTypeRaw) =>
      val effectTypeInst = effectTypeRaw match {
        case NamedType(effectId, typeArgs, args) =>
          if (args.nonEmpty) {
            er.reportError("capability type cannot take arguments", posOpt)
          }
          if (!resolutionCtx.isEffect(effectId)) {
            er.reportError(s"$effectId is not a capability", posOpt)
          }
          NamedType(effectId, typeArgs.map(instantiateType(_, None, currScope, posOpt)), List.empty)
        case _ =>
          er.reportError(s"malformed capability type: $effectTypeRaw is not a capability", posOpt)
          effectTypeRaw
      }
      CapabilityType(effectTypeInst)
    case tv: TypeVariable => tv
    case UnionType(types) =>
      UnionType(for tpe <- types yield {
        instantiateType(tpe, ambientVarianceOpt, currScope, posOpt)
      })
    case IntersectionType(types) =>
      IntersectionType(for tpe <- types yield {
        instantiateType(tpe, ambientVarianceOpt, currScope, posOpt)
      })
    case TernaryType(cond, left, right) =>
      enforcePurity(cond, "ternary type condition", posOpt)
      TernaryType(cond, instantiateType(left, ambientVarianceOpt, currScope, posOpt), instantiateType(right, ambientVarianceOpt, currScope, posOpt))
    case tpe@RefinedType(baseTypeRaw, predicate) =>
      if (baseTypeRaw == DoubleType) {
        er.reportError(s"$DoubleType cannot be refined", posOpt)
      }
      val baseTypeInst = instantiateType(baseTypeRaw, ambientVarianceOpt, currScope, posOpt)
      val tmpPredScope = Scope.nestedInsideNodeOpt(currScope, None)
      tmpPredScope.saveSmartcast(itValue, baseTypeRaw)
      val predicateType = typeFormula(predicate, tmpPredScope, posOpt)
      if (!subtypingCtx.isSubtype(predicateType, BooleanType)(using CheckOnly)) {
        er.reportError(s"predicate should have type $BooleanType", posOpt)
      }
      enforcePurity(predicate, "predicate", posOpt)
      RefinedType(baseTypeInst, predicate)
    case tpe@IntRangeType(lbOpt, ubOpt) =>
      val lbOk = lbOpt.forall(checkIntRangeBound(_, "lower", currScope, posOpt))
      val ubOk = ubOpt.forall(checkIntRangeBound(_, "upper", currScope, posOpt))
      if lbOk && ubOk then tpe else tpe.baseType
    case tpe@NullableType(nullatedTypeRaw) =>
      val nullatedTypeInst = instantiateType(nullatedTypeRaw, ambientVarianceOpt, currScope, posOpt)
      nullatedTypeInst match {
        case nullatedType@(NothingType | NullType) =>
          er.warn(s"useless '${Operator.QuestionMark}': $tpe is equivalent to $nullatedType", posOpt)
        case _ => ()
      }
      NullableType(nullatedTypeInst)
  }

  private def checkIntRangeBound(bound: Formula, upperOrLower: String, currScope: Scope, posOpt: Option[Position])(using TypeParamsContext): Boolean = {
    given SubtypeCheckingMode = CheckOnly

    val tpe = typeFormula(bound, currScope, posOpt)
    val boundOk = subtypingCtx.isSubtype(tpe, IntType)
    if (!boundOk) {
      er.reportError(s"$upperOrLower bound of range has type $tpe, but only integers and chars are allowed", posOpt)
    }
    enforcePurity(bound, s"range type bound", posOpt)
    boundOk
  }

  private def makeDeductionsIfNothing(tpe: Type, scope: Scope)(using TypeParamsContext): Unit = {
    val smartcasts = dealiasingCtx.dealiasType(tpe) match {
      case NothingType | TernaryType(_, NothingType, NothingType) =>
        scope.markHasExited()
        List.empty
      case TernaryType(cond, left, NothingType) =>
        smartcastsFromAssumption(simplifyBool(cond), scope)
      case TernaryType(cond, NothingType, right) =>
        smartcastsFromAssumption(simplifyBool(LogicalNot(cond)), scope)
      case _ => List.empty
    }
    for ((subject, smartcastType) <- smartcasts) {
      scope.saveSmartcast(subject, smartcastType)
    }
  }

  private def instantiateNamedType(namedType: NamedType, ambientVarianceOpt: Option[Variance], currScope: Scope, posOpt: Option[Position], subTIfInSuperTPos: Option[TypeIdentifier])
                                  (using typeParamsCtx: TypeParamsContext): NamedType = {
    val NamedType(typeName, typeArgs, args) = namedType
    if (resolutionCtx.isEffect(typeName)) {
      er.reportError(s"$typeName is an effect type, it can only be used as a capability (#$typeName)", posOpt)
    }
    typeParamsCtx.resolve(typeName) match {
      case Some(tpInfo) =>
        subTIfInSuperTPos.foreach { subT =>
          // TODO is there a way of allowing that? Most likely not really, but that could be powerful...
          er.reportError(s"$subT cannot extend its own type parameter", posOpt)
        }
        if (typeArgs.nonEmpty) {
          er.reportError(s"$typeName is a type variable, hence it cannot take type arguments", posOpt)
        }
        if (args.nonEmpty) {
          er.reportError(s"$typeName is a type variable, hence it cannot take arguments", posOpt)
        }
        for {
          tpVariance <- tpInfo.varianceOpt
          ambientVariance <- ambientVarianceOpt
          if !tpVariance.isAssignableTo(ambientVariance)
        } {
          er.reportError(s"variance error: $tpVariance type parameter $typeName is not allowed in this position", posOpt)
        }
        namedType
      case None => resolutionCtx.resolveTypeSig(typeName) match {
        case Some(sig) =>
          if (subTIfInSuperTPos.isDefined && sig.typeParams.nonEmpty && typeArgs.isEmpty) {
            er.reportError(s"missing type arguments for $typeName", posOpt)
          }
          val (typeArgsSubst, _) = instantiateTypes(sig.typeParams, typeArgs, Map.empty, subtypingCtx, currScope, posOpt, Some(s"application of type $typeName"))
          val argsWithTypes = args.map(arg => Some(arg) -> typeFormula(arg, currScope, posOpt))
          for (arg <- args) {
            enforcePurity(arg, "type alias argument", posOpt)
          }
          val paramsWithType = sig.params.map { case (paramId, (paramType, paramVal)) =>
            Some(paramVal) -> paramType.substitute(typeArgsSubst, Map.empty)
          }
          val paramsSubst = checkArgumentsList(paramsWithType, argsWithTypes, s"application of ${sig.id}", currScope, posOpt)
          sig.toType(typeArgsSubst, paramsSubst)
        case None =>
          er.reportError(s"type not found: $typeName", posOpt)
          namedType
      }
    }
  }

  def typeConstructorParam(param: ConstructorParam, owner: UserInstantiableTypeSig, typeParamsCtx: TypeParamsContext, posOpt: Option[Position]): ConstructorParam = {
    given TypeParamsContext = typeParamsCtx

    val sigScope = owner.sigScope
    param match {
      case NonFieldConstructorParam(id, typeRaw, value, defaultInitializerOpt) =>
        val typeInst = instantiateType(typeRaw, Some(Covariant), sigScope, posOpt)
        sigScope.saveType(value, typeInst)
        NonFieldConstructorParam(id, typeInst, value, defaultInitializerOpt)
      case field: Field => typeField(field, owner, typeParamsCtx, posOpt, isEncapsulatedField = false)
    }
  }

  def typeField(field: Field, owner: UserInstantiableTypeSig, typeParamsCtx: TypeParamsContext, posOpt: Option[Position], isEncapsulatedField: Boolean): Field = {
    given TypeParamsContext = typeParamsCtx

    val sigScope = owner.sigScope
    val convertedField = field match {
      case ReassignableField(id, typeRaw, value, defaultInitializerOpt) =>
        val typeInst = instantiateType(typeRaw, Some(Invariant), sigScope, posOpt)
        forbidCapabilityTypeInField(id, typeInst, posOpt)
        sigScope.saveType(value, typeInst)
        ReassignableField(id, typeInst, value, defaultInitializerOpt)
      case field: StableField => typeStableField(field, owner, typeParamsCtx, posOpt, isEncapsulatedField)
    }
    convertedField
  }

  def typeStableField(field: StableField, owner: DeclSignature, typeParamsCtx: TypeParamsContext, posOpt: Option[Position], isEncapsulatedField: Boolean): StableField = {
    given TypeParamsContext = typeParamsCtx

    val sigScope = owner.sigScope
    val StableField(id, typeRaw, value, isPublishedAsMethod, defaultInitializerOpt) = field
    val typeInst = instantiateType(typeRaw, Some(Covariant), sigScope, posOpt)
    forbidCapabilityTypeInField(id, typeInst, posOpt)
    sigScope.saveType(value, typeInst)
    StableField(id, typeInst, value, isPublishedAsMethod, defaultInitializerOpt)
  }

  private def forbidCapabilityTypeInField(fieldId: FunOrVarId, fieldType: Type, posOpt: Option[Position]): Unit = {
    if (resolutionCtx.isCapabilityHoldingType(fieldType)) {
      er.reportError(s"field $fieldId has a capability type, which is forbidden", posOpt)
    }
  }

  def typeTypeTypeParam(typeTypeParamInfo: TypeTypeParamInfo, currScope: Scope, posOpt: Option[Position])
                       (using typeParamsCtx: TypeParamsContext): TypeTypeParamInfo = {
    val TypeTypeParamInfo(tid, variance, upperBoundOpt, lowerBoundOpt) = typeTypeParamInfo
    TypeTypeParamInfo(tid, variance,
      upperBoundOpt.map {
        instantiateType(_, None, currScope, posOpt)
      },
      lowerBoundOpt.map {
        instantiateType(_, None, currScope, posOpt)
      })
  }

  def typeFunTypeParam(functionTypeParamInfo: FunctionTypeParamInfo, currScope: Scope, posOpt: Option[Position])
                      (using typeParamsCtx: TypeParamsContext): FunctionTypeParamInfo = {
    val FunctionTypeParamInfo(tid, upperBoundOpt, lowerBoundOpt) = functionTypeParamInfo
    FunctionTypeParamInfo(tid,
      upperBoundOpt.map {
        instantiateType(_, None, currScope, posOpt)
      },
      lowerBoundOpt.map {
        instantiateType(_, None, currScope, posOpt)
      }
    )
  }

  def typeFunSig(functionSignature: FunctionSignature, ownerTypeParamsCtx: TypeParamsContext): FunctionSignature = solver.onNewFrame {
    val FunctionSignature(ownerName, functionName, typeParamsRaw, paramsInclThisRaw, precondOpt, retTypeRaw, sigScope, visibility, overridability, purity, publicBodyFormulaOpt, declPosOpt, isSynthetic) = functionSignature

    val (typeParamsInst, fullTypeParamsCtx) = processTypeParamsAccumulating(ownerTypeParamsCtx, typeParamsRaw) {
      typeFunTypeParam(_, functionSignature.sigScope, functionSignature.declPosOpt)
    }

    given TypeParamsContext = fullTypeParamsCtx

    val paramsInclThisInst = mutable.LinkedHashMap.empty[NamedIdValue, Type]
    var isReceiver = true
    for (paramId, paramTypeRaw) <- paramsInclThisRaw do {
      val paramTypeInst = instantiateType(paramTypeRaw, if isReceiver then None else Some(Contravariant), functionSignature.sigScope, functionSignature.declPosOpt)
      if (sigScope.valuesCtx.globalCtx.getNameOfObject(paramId).isEmpty) {
        sigScope.saveType(paramId, paramTypeInst)
      }
      paramsInclThisInst.addOne(paramId -> paramTypeInst)
      isReceiver = false
    }
    precondOpt.foreach { precond =>
      val precondType = typeFormula(precond, sigScope, declPosOpt)
      if (!subtypingCtx.isSubtype(precondType, BooleanType)(using CheckOnly)) {
        er.reportError(s"precondition must have type $BooleanType", declPosOpt)
      }
      enforcePurity(precond, "precondition", declPosOpt)
      solver.assert(precond)
    }
    val retTypeInst = instantiateType(retTypeRaw, Some(Covariant), functionSignature.sigScope, functionSignature.declPosOpt)
    retTypeInst.baseType match {
      case retTypeBase@(UnitType | NothingType) if functionSignature.publicBodySummaryOpt.isDefined =>
        er.reportError(s"@${Keyword.Public} is not allowed on a method that returns $retTypeBase", functionSignature.declPosOpt)
      case DoubleType if functionSignature.publicBodySummaryOpt.isDefined =>
        er.reportError(s"@${Keyword.Public} is not allowed on a method that returns $DoubleType, as refinements on $DoubleType are not supported", functionSignature.declPosOpt)
      case _ => ()
    }
    val funSig = FunctionSignature(ownerName, functionName, typeParamsInst, SeqMap.from(paramsInclThisInst), precondOpt,
      retTypeInst, sigScope, visibility, overridability, purity, publicBodyFormulaOpt, declPosOpt, isSynthetic)
    if isSynthetic then funSig else checkingAllTypeVarsResolved(funSig)
  }

  def typeTypeAliasSig(typealiasSig: TypeAliasSignature): TypeAliasSignature = solver.onNewFrame {
    val TypeAliasSignature(id, typeParamsRaw, paramsRaw, rhsRaw, visibility, isOpaque, sigScope, declPosOpt) = typealiasSig

    checkTypeParamsAreDistinct(typeParamsRaw, declPosOpt)
    val (typeParamsInst, fullTypeParamsCtx) = processTypeParamsAccumulating(TypeParamsContext.empty, typeParamsRaw) {
      typeTypeTypeParam(_, sigScope, declPosOpt)
    }
    val paramsInst = for ((paramId, (paramTypeRaw, paramVal)) <- paramsRaw) yield {
      val paramTypeInst = instantiateType(paramTypeRaw, None, sigScope, declPosOpt)(using fullTypeParamsCtx)
      sigScope.saveType(paramVal, paramTypeInst)(using fullTypeParamsCtx, dealiasingCtx, typeSimplifier, resolutionCtx, proxyStore)
      (paramId, (paramTypeInst, paramVal))
    }
    val rhsInst = instantiateType(rhsRaw, None, sigScope, declPosOpt)(using fullTypeParamsCtx)
    dealiasingCtx.dealiasType(rhsInst).asRefinedType.flattenedRefinement.baseType match {
      case NamedType(btid, _, _) if resolutionCtx.resolveTypeSig(btid).exists(!_.visibility.isAtLeastAsPermissiveAs(typealiasSig.visibility)) =>
        er.reportError(s"type ${typealiasSig.sigName} is not allowed to alias $btid, as it expands its visibility", declPosOpt)
      case _ => ()
    }
    checkingAllTypeVarsResolved {
      TypeAliasSignature(id, typeParamsInst, paramsInst, rhsInst, visibility, isOpaque, sigScope, declPosOpt)
    }
  }

  def typeInterfaceSig(interfaceSig: InterfaceSignature): InterfaceSignature = solver.onNewFrame {
    val InterfaceSignature(id, typeParamsRaw, functionsRaw, directSupertypesRaw, visibility, sigScope, declPosOpt) = interfaceSig

    checkTypeParamsAreDistinct(typeParamsRaw, declPosOpt)
    val (typeParamsInst, fullTypeParamsCtx) = processTypeParamsAccumulating(TypeParamsContext.empty, typeParamsRaw) {
      typeTypeTypeParam(_, sigScope, declPosOpt)
    }
    saveReceiverType(interfaceSig, fullTypeParamsCtx)
    val functionsInst = for (funId, funSig) <- functionsRaw yield {
      funId -> typeFunSig(funSig, fullTypeParamsCtx)
    }
    val directSuperTypesInst = typeSupertypesAsInterfaces(interfaceSig, resolutionCtx, fullTypeParamsCtx)
    checkingAllTypeVarsResolved {
      InterfaceSignature(id, typeParamsInst, functionsInst, directSuperTypesInst, visibility, sigScope, declPosOpt)
    }
  }

  def typeClassSig(classSig: ClassSignature): ClassSignature = solver.onNewFrame {
    val ClassSignature(id, typeParamsRaw, constructorParamsRaw, encapsulatedFieldsRaw, functionsRaw, directSupertypesRaw, visibility, sigScope, declPosOpt) = classSig

    checkTypeParamsAreDistinct(typeParamsRaw, declPosOpt)
    val (typeParamsInst, fullTypeParamsCtx) = processTypeParamsAccumulating(TypeParamsContext.empty, typeParamsRaw) {
      typeTypeTypeParam(_, sigScope, declPosOpt)
    }
    saveReceiverType(classSig, fullTypeParamsCtx)
    val constructorParamsInst = typeFieldsUsing(typeConstructorParam(_, classSig, fullTypeParamsCtx, declPosOpt))(constructorParamsRaw)
    val encapsulatedFieldsInst = typeFieldsUsing(typeField(_, classSig, fullTypeParamsCtx, declPosOpt, isEncapsulatedField = true))(encapsulatedFieldsRaw)
    val functionsInst = for (funId, funSig) <- functionsRaw yield {
      funId -> typeFunSig(funSig, fullTypeParamsCtx)
    }
    val directSuperTypesInst = typeSupertypesAsInterfaces(classSig, resolutionCtx, fullTypeParamsCtx)
    checkingAllTypeVarsResolved {
      ClassSignature(id, typeParamsInst, constructorParamsInst, encapsulatedFieldsInst, functionsInst, directSuperTypesInst, visibility, sigScope, declPosOpt)
    }
  }

  def typeObjectSig(objSig: ObjectSignature): ObjectSignature = solver.onNewFrame {
    val ObjectSignature(id, functionsRaw, directSupertypesRaw, visibility, sigScope, declPosOpt) = objSig

    val functionsInst = for (funId, funSig) <- functionsRaw yield {
      funId -> typeFunSig(funSig, TypeParamsContext.empty)
    }
    val directSuperTypesInst = typeSupertypes(objSig, "interface", resolutionCtx, TypeParamsContext.empty)
    checkingAllTypeVarsResolved {
      ObjectSignature(id, functionsInst, directSuperTypesInst, visibility, sigScope, declPosOpt)
    }
  }

  def typeSealedInterfaceSig(sealedInterfaceSig: SealedInterfaceSignature): SealedInterfaceSignature = solver.onNewFrame {
    val SealedInterfaceSignature(id, typeParamsRaw, functionsRaw, directSupertypesRaw, directSubtypes, visibility, sigScope, declPosOpt) = sealedInterfaceSig

    checkTypeParamsAreDistinct(typeParamsRaw, declPosOpt)
    val (typeParamsInst, fullTypeParamsCtx) = processTypeParamsAccumulating(TypeParamsContext.empty, typeParamsRaw) {
      typeTypeTypeParam(_, sigScope, declPosOpt)
    }
    saveReceiverType(sealedInterfaceSig, fullTypeParamsCtx)
    val functionsInst = for (funId, funSig) <- functionsRaw yield {
      funId -> typeFunSig(funSig, fullTypeParamsCtx)
    }
    val directSupertypesInst = typeSuperTypesAsPossiblySealedInterfaces(sealedInterfaceSig, resolutionCtx, fullTypeParamsCtx)
    checkingAllTypeVarsResolved {
      SealedInterfaceSignature(id, typeParamsInst, functionsInst, directSupertypesInst, directSubtypes, visibility, sigScope, declPosOpt)
    }
  }

  def typeDataclassSig(dataclassSig: DataclassSignature): DataclassSignature = solver.onNewFrame {
    val DataclassSignature(id, typeParamsRaw, fieldsRaw, functionsRaw, directSupertypesRaw, visibility, sigScope, declPosOpt) = dataclassSig

    checkTypeParamsAreDistinct(typeParamsRaw, declPosOpt)
    val (typeParamsInst, fullTypeParamsCtx) = processTypeParamsAccumulating(TypeParamsContext.empty, typeParamsRaw) {
      typeTypeTypeParam(_, sigScope, declPosOpt)
    }
    saveReceiverType(dataclassSig, fullTypeParamsCtx)
    val fieldsInst = typeFieldsUsing(typeStableField(_, dataclassSig, fullTypeParamsCtx, declPosOpt, isEncapsulatedField = false))(fieldsRaw)
    val functionsInst = for (funId, funSig) <- functionsRaw yield {
      funId -> typeFunSig(funSig, fullTypeParamsCtx)
    }
    val directSupertypesInst = typeSuperTypesAsPossiblySealedInterfaces(dataclassSig, resolutionCtx, fullTypeParamsCtx)
    checkingAllTypeVarsResolved {
      DataclassSignature(id, typeParamsInst, fieldsInst, functionsInst, directSupertypesInst, visibility, sigScope, declPosOpt)
    }
  }

  def typeEffectSig(effectSig: EffectSignature): EffectSignature = solver.onNewFrame {
    val EffectSignature(id, typeParamsRaw, paramsRaw, resumeTypeRaw, visibility, sigScope, declPosOpt) = effectSig

    checkTypeParamsAreDistinct(typeParamsRaw, declPosOpt)
    val (typeParamsInst, fullTypeParamsCtx) = processTypeParamsAccumulating(TypeParamsContext.empty, typeParamsRaw) {
      typeFunTypeParam(_, sigScope, declPosOpt)
    }

    given TypeParamsContext = fullTypeParamsCtx

    val paramsInst = mutable.LinkedHashMap.empty[FunOrVarId, (Type, NamedIdValue)]
    for (paramId, (paramTypeRaw, idVal)) <- paramsRaw do {
      val paramTypeInst = instantiateType(paramTypeRaw, None, effectSig.sigScope, effectSig.declPosOpt)
      sigScope.saveType(idVal, paramTypeInst)
      paramsInst.addOne(paramId -> (paramTypeInst, idVal))
    }
    val resumeTypeInst = instantiateType(resumeTypeRaw, None, sigScope, declPosOpt)
    if (visibility != TypeVisibility.Public) {
      er.reportError(s"effects must have ${TypeVisibility.Public} visibility", declPosOpt)
    }
    checkingAllTypeVarsResolved {
      EffectSignature(id, typeParamsInst, SeqMap.from(paramsInst), resumeTypeInst, visibility, sigScope, declPosOpt)
    }
  }

  private def saveReceiverType(sig: TypeSignature, typeParamsCtx: TypeParamsContext): Unit = {
    val thisVal = sig.sigScope.getLocalValuesContextUnsafe.getThisValue.get
    val tpe = sig.toType(Map.empty, Map.empty)
    sig.sigScope.saveType(thisVal, tpe)(using typeParamsCtx)
  }

  private def typeFieldsUsing[P <: ConstructorParam](indivTypingFunc: P => P)
                                                    (fieldsRaw: SeqMap[FunOrVarId, P]) = {
    val fieldsInstB = SeqMap.newBuilder[FunOrVarId, P]
    for ((id, rawField) <- fieldsRaw) {
      val typedField = indivTypingFunc(rawField)
      fieldsInstB.addOne(id -> typedField)
    }
    val fieldsInst = fieldsInstB.result()
    fieldsInst
  }

  private def checkingAllTypeVarsResolved[S <: DeclSignature](sig: S): S = {
    for ((tv, descr) <- sig.typeVarsWithDescr) {
      if (!tv.isResolved) {
        er.reportError(s"type variable $tv in $descr could not be resolved in a way that preserves encapsulation", sig.declPosOpt)
        tv.resolve(NullableType(AnyType))
      }
      tv.lock()
    }
    sig
  }

  private def applyBranchInfo(scope: Scope, rawBranchInfo: BranchingInfo, checkDeadCode: Boolean = true)(using TypeParamsContext): Unit = {
    val branchInfo = rawBranchInfo.crossObjData
    for ((subject, smartcastData) <- branchInfo.smartcasts) {
      for {
        originalType <- detectTypeForSmartcast(subject, scope)
        smartcastTypeRaw <- smartcastData.tryToSmartcast(dealiasingCtx.dealiasType(originalType).withTypeVarsExpanded, resolutionCtx.typesReasoningCache)
      } {
        val smartcastType = typeSimplifier.simplifyType(smartcastTypeRaw)
        if (smartcastType.isProvablyNonNull) {
          scope.saveNonNull(subject)
        }
        if (smartcastType == NothingType) {
          scope.markHasExited()
          scope.insertInstrDuringTraversal(Unreachable())
        } else {
          scope.saveSmartcast(subject, smartcastType)
        }
      }
    }
    for {
      assumption <- branchInfo.assumptions
      if assumption.isPure && !dependsOnDoubleVal(assumption, scope)
    } {
      assumption match {
        case Equality(lhs, rhs) =>
          scope.eMerge(lhs, rhs)
        case RefEquality(lhs, rhs) =>
          scope.eMerge(lhs, rhs)
        case _ => ()
      }
      solver.assert(assumption)
      val smartcasts =
        smartcastsFromAssumption(assumption, scope)
          ++ proxyStore.developNearestOpt(assumption).toList.flatMap(smartcastsFromAssumption(_, scope))
          ++ proxyStore.developDeepOpt(assumption).toList.flatMap(smartcastsFromAssumption(_, scope))
      smartcasts.foreach { (subject, smartcastType) =>
        scope.saveSmartcast(subject, smartcastType)
      }
    }
    if (checkDeadCode && solver.checkUnsat()) {
      scope.markHasExited()
      scope.insertInstrDuringTraversal(Unreachable())
    }
  }

  private def smartcastsFromAssumption(assumption: Formula, scope: Scope)(using TypeParamsContext): List[(Formula, Type)] = assumption match {
    case LogicalAnd(lhs, rhs) =>
      smartcastsFromAssumption(lhs, scope) ++ smartcastsFromAssumption(rhs, scope)
    case assumption =>
      solver.assert(assumption)
      val smartcasts = assumption match {
        case LessOrEq(lhs, rhs) =>
          solver.takeType(lhs, scope.getCurrentTypeOf(lhs))
          solver.takeType(rhs, scope.getCurrentTypeOf(rhs))
          leqToSmartcasts(lhs, rhs, scope)
        case LessThan(lhs, rhs) =>
          solver.takeType(lhs, scope.getCurrentTypeOf(lhs))
          solver.takeType(rhs, scope.getCurrentTypeOf(rhs))
          ltToSmartcasts(lhs, rhs, scope)
        case developedAssumption =>
          extractPredicateIntoSmartcastType(developedAssumption, scope).mapVals(typeSimplifier.simplifyType)
      }
      val nullVal = scope.valuesCtx.globalCtx.nullVal
      // TODO code smell: effects in a method that looks functional
      assumption match {
        case LogicalNot(eq@(Equality(_, _) | RefEquality(_, _))) =>
          val lhs = eq.lhs
          val rhs = eq.rhs
          if (lhs == nullVal) {
            scope.saveNonNull(rhs)
          } else if (rhs == nullVal) {
            scope.saveNonNull(lhs)
          }
        case _ => ()
      }
      smartcasts
  }

  private def leqToSmartcasts(lhs: Formula, rhs: Formula, scope: Scope)(using TypeParamsContext): List[(Formula, Type)] = {
    if (dependsOnDoubleVal(lhs, scope) || dependsOnDoubleVal(rhs, scope)) {
      return List.empty
    }
    val directlyInferredSmartcastOpt =
      if (lhs.typeCanMention(rhs)) {
        Some(lhs -> IntRangeType.ofUpperBound(rhs))
      } else if (rhs.typeCanMention(lhs)) {
        Some(rhs -> IntRangeType.ofLowerBound(lhs))
      } else None
    val linear = linearize(Plus(lhs, Neg(rhs)))
    var smartcastSubjectOpt = Option.empty[(Formula, Int)]
    val otherTerms = mutable.ListBuffer.empty[(Formula, Int)]
    for (term@(f, idx) <- linear) {
      if (smartcastSubjectOpt.isEmpty && linear.forall((lf, _) => lf == f || f.typeCanMention(lf))) {
        smartcastSubjectOpt = Some(term)
      } else {
        otherTerms.addOne(term)
      }
    }
    val linSmartcastOpt = smartcastSubjectOpt match {
      case Some((smartcastSubject, smartcastSubjectCoef)) if otherTerms.forall((f, coef) => coef % Math.abs(smartcastSubjectCoef) == 0) =>
        val bound = otherTerms.foldLeft[Formula](IntConst(0)) {
          case (acc, (f, coef)) =>
            Plus(acc, Times(IntConst(-coef / smartcastSubjectCoef), f))
        }
        val range = typeSimplifier.simplifyType(
          if smartcastSubjectCoef < 0
          then IntRangeType.ofLowerBound(bound)
          else IntRangeType.ofUpperBound(bound)
        )
        Some(smartcastSubject -> range)
      case _ => None
    }
    directlyInferredSmartcastOpt.toList ++ linSmartcastOpt
  }

  private def ltToSmartcasts(lhs: Formula, rhs: Formula, scope: Scope)(using TypeParamsContext): List[(Formula, Type)] = {
    import compiler.irs.ircorne.FormulasDsl.*
    leqToSmartcasts(lhs + 1, rhs, scope)
  }

  private def extractPredicateIntoSmartcastType(condition: Formula, scope: Scope)(using TypeParamsContext): List[(Formula, RefinedType)] = {

    def performSubst(holes: List[Formula]): List[(Formula, RefinedType)] = {
      for {
        itSubstTarget <- findFormulaWhoseTypeCanMentionAllOthers(holes).toList
        baseType <- detectTypeForSmartcast(itSubstTarget, scope)
        if baseType.baseType != DoubleType
      } yield {
        val predicate = condition.substitute(itSubstTarget, itValue)
        itSubstTarget -> RefinedType(baseType, predicate)
      }
    }

    condition match {
      case LogicalAnd(lhs, rhs) =>
        extractPredicateIntoSmartcastType(lhs, scope) ++ extractPredicateIntoSmartcastType(rhs, scope)
      case LogicalNot(operand) =>
        extractPredicateIntoSmartcastType(operand, scope).mapVals {
          case RefinedType(baseType, predicate) => RefinedType(baseType, simplifyBool(LogicalNot(predicate)))
        }
      case FunCall(receiver, func, typeArgs, args) =>
        performSubst(receiver :: args)
      case ClosureCall(callee, closureTypingTarget, args) =>
        performSubst(callee :: args)
      case condition =>
        performSubst(holesForConstantEquality(condition).toList)
    }
  }

  private def holesForConstantEquality(f: Formula): Set[Formula] = f match {
    case Equality(lhs: IdValue, rhs: ConstFormula) => Set(lhs)
    case Equality(lhs: ConstFormula, rhs: IdValue) => Set(rhs)
    case LogicalOr(lhs, rhs) => holesForConstantEquality(lhs).intersect(holesForConstantEquality(rhs))
    case _ => Set.empty
  }

  private def findFormulaWhoseTypeCanMentionAllOthers(formulas: Iterable[Formula]): Option[Formula] =
    formulas.findUnique(candidate => formulas.forall(otherFormula => otherFormula == candidate || candidate.typeCanMention(otherFormula)))

  private def reportImpurity(msg: String, posOpt: Option[Position]): Unit = executionEnvirOpt.foreach { execEnvir =>
    execEnvir.reportImpurity(msg, posOpt, er)
  }

  private def errorMessagesForCapturedImpurities(scope: Scope, params: Set[IdValue], capturerDescr: String)(using TypeParamsContext): List[String] = for {
    fv <- scope.freeVals.toList.filterNot(params.contains)
    tpe = scope.getCurrentTypeOf(fv)
    if resolutionCtx.isCapabilityHoldingType(tpe)
  } yield s"$capturerDescr captures value ${proxyStore.developNearest(fv)} of capability type $tpe, which is forbidden"

  private def resolveFunSigAndCheckArgs(receiver: Formula, invkTarget: InvocationTarget, callTypeArgs: List[Type],
                                        callArgs: List[Formula], scope: Scope, returnTypeCandidates: Iterable[Type], posOpt: Option[Position])
                                       (using tParamsCtx: TypeParamsContext): (returnType: Type, instantiatedReceiverTypeArgs: List[Type], instantiatedFunTypeArgs: List[Type]) = {
    val receiverType = typeFormula(receiver, scope, posOpt)

    def errorCase() = {
      if (invkTarget.funId == StdLib.autoIteratorFunId) {
        er.reportError(s"type $receiverType cannot be iterated, as it has no ${StdLib.autoIteratorFunId} method", posOpt)
      } else {
        er.reportError(s"method ${FunctionDescriptor(invkTarget.funId, callArgs.size)} not found in type $receiverType", posOpt)
      }
      irModif {
        invkTarget.markUnresolvable()
      }
      (NothingType, callTypeArgs, List.empty)
    }

    val typedCallArgs = callArgs.map(arg => Some(arg) -> typeFormula(arg, scope, posOpt))
    dealiasingCtx.dealiasType(receiverType.withTypeVarsExpanded).withTypeVarsExpanded.ignoreNullabilityShallow.asRefinedType.baseType match {
      case NothingType => (NothingType, List.empty, List.empty)
      case NamedType(receiverTypeName, receiverTypeArgs, receiverArgs) =>
        val targetDesc = FunctionDescriptor(invkTarget.funId, typedCallArgs.size)
        resolutionCtx.resolveFunSig(receiverTypeName, targetDesc, typedCallArgs.map(_._2)) match {
          case FuncResolResult.Success(ownerSig, funSig) =>
            if (funSig.visibility == FuncVisibility.Private && receiverTypeName != funSig.ownerName) {
              er.reportError(s"illegal access to ${FuncVisibility.Private} method ${funSig.functionName}", posOpt)
            } else if (funSig.visibility == FuncVisibility.Private && currEnvirExposesImplemOutsideClass) {
              er.reportError(s"invocation of ${FuncVisibility.Private} method ${funSig.functionName} is not allowed in ${FuncVisibility.Public} method with @${Keyword.Public} body", posOpt)
            }
            val (receiverTypeSubst, instRecTypeArgs) = instantiateTypes(ownerSig.typeParams, receiverTypeArgs, Map.empty, subtypingCtx, scope, posOpt, None)
            val (callTypeSubst, instFunTypeArgs) = instantiateTypes(funSig.typeParams, callTypeArgs, Map(funSig.receiverVal -> receiver), subtypingCtx, scope, posOpt, Some(s"type $receiverTypeName"))
            val composedTypeSubst = receiverTypeSubst ++ callTypeSubst
            val allArgsSubst = funSig.paramsInclThis.keys.zip(receiver :: callArgs.map(proxyStore.developNearest(_))).toMap[IdValue, Formula]
            if (funSig.sigName == ConstructorFunId) {
              returnTypeCandidates.headOption.foreach { cand =>
                unifyTypes(cand.substitute(Map.empty, allArgsSubst), funSig.retType.withTypeVarsExpanded.substitute(composedTypeSubst, allArgsSubst))
              }
            }
            val paramTypesInclThis = funSig.paramsInclThis.map { (paramVal, tpe) =>
              Some(paramVal) -> tpe.substitute(composedTypeSubst, Map.empty)
            }
            val argsSubst = checkArgumentsList(paramTypesInclThis, (Some(receiver), receiverType) :: typedCallArgs,
              s"call to ${invkTarget.funId}", scope, posOpt, argsIncludeReceiver = true)
            funSig.precondOpt.foreach { precondRaw =>
              val precondSubst = precondRaw.substitute(argsSubst)
              if (!solver.canProve(precondSubst)) {
                er.reportError(s"illegal call to ${funSig.functionName}: I cannot prove that its precondition $precondSubst holds", posOpt)
              }
              solver.assert(precondSubst)
            }
            val instantiatedRetTypeBeforeSimplification = funSig.retTypePossiblyRefinedWithBodyNoSimplify.withTypeVarsExpanded.substitute(composedTypeSubst, argsSubst).withDependenciesTransformed(proxyStore.developNearest(_))
            val instantiatedRetTypeDealiased = dealiasingCtx.dealiasType(instantiatedRetTypeBeforeSimplification)
            val instantiatedRetTypeSimplified = typeSimplifier.simplifyType(instantiatedRetTypeDealiased match {
              case instantiatedRetTypeDealiased: TernaryType => instantiatedRetTypeDealiased
              case _ => instantiatedRetTypeBeforeSimplification
            })
            irModif {
              invkTarget.resolve(ownerSig, funSig, instantiatedRetTypeSimplified)
            }
            if (!funSig.isPure) {
              executionEnvirOpt.foreach { execEnvir =>
                execEnvir.reportImpurity(s"illegal call to impure method ${funSig.functionName}", posOpt, er)
              }
            }
            (instantiatedRetTypeSimplified, instRecTypeArgs, instFunTypeArgs)
          case _ => errorCase()
        }
      case _ => errorCase()
    }
  }

  private def typeClosureCall(callee: Formula, calleeType: Type, closureTypingTarget: ClosureTypingTarget, argsAndTypes: List[(Some[Formula], Type)], currScope: Scope, posOpt: Option[Position])
                             (using TypeParamsContext): Type = {
    requireNonNullable(calleeType.withTypeVarsExpanded, "closure", posOpt) match {
      case calleeType@ClosureType(paramTypes, rawResultType, enforcedPure) =>
        irModif {
          closureTypingTarget.resolve(calleeType)
        }
        checkArgumentsList(paramTypes.map(None -> _), argsAndTypes, "closure invocation", currScope, posOpt)
        if (!enforcedPure) {
          reportImpurity("illegal invocation of an impure closure in a pure method or closure", posOpt)
        }
        if (enforcedPure) {
          proxyStore.developDeep(callee) match {
            case PureClosureValue(params, body, closureVal) =>
              val absIntAssumptions = params.zip(argsAndTypes.map(_._2)).toMap
              absInt.interpretUnderAssumptions(body, absIntAssumptions, None).getOrElse(rawResultType)
            case _ => rawResultType
          }
        } else rawResultType
      case calleeType =>
        er.reportError(s"$calleeType is not callable", posOpt)
        NothingType
    }
  }

  private def resolveFieldAccess(owner: Formula, ownerType: Type, fieldResolTarget: FieldResolutionTarget, currScope: Scope,
                                 isWrite: Boolean, posOpt: Option[Position])
                                (using TypeParamsContext): Type = {
    def errorCase() = {
      er.reportError(s"field ${fieldResolTarget.fieldId} not found or not accessible in type $ownerType", posOpt)
      irModif {
        fieldResolTarget.markUnresolvable()
      }
      NothingType
    }

    val owt = requireNonNullable(ownerType.withTypeVarsExpanded, s"owner of field ${fieldResolTarget.fieldId}", posOpt)
    dealiasingCtx.dealiasType(owt.withTypeVarsExpanded).withTypeVarsExpanded.asRefinedType.baseType match {
      case NothingType => NothingType
      case NamedType(typeName, typeArgs, args) =>
        resolutionCtx.resolveFieldAccess(typeName, fieldResolTarget.fieldId) match {
          case FieldResolResult.Success(ownerSig, field) if receiverIsThisPtr(currScope, owner) =>
            val (typeSubst, _) = instantiateTypes(ownerSig.typeParams, typeArgs, Map.empty, subtypingCtx, currScope, posOpt, None)
            val instantiatedFieldType =
              field.tpe.substitute(typeSubst, Map.empty)
                .withDependenciesTransformed(_.transformParamValsIntoSelectOn(owner, ownerSig))
                .withDependenciesTransformed(proxyStore.developNearest(_))
            irModif {
              fieldResolTarget.resolve(ownerSig, instantiatedFieldType)
            }
            if (isWrite && field.isStable) {
              er.reportError(s"illegal update of ${Keyword.Val}-field ${field.id}", posOpt)
            }
            if (!field.isStable) {
              executionEnvirOpt.foreach { execEnvir =>
                val accessQualif = if isWrite then "write" else "read"
                execEnvir.reportImpurity(s"illegal $accessQualif access to impure field ${field.id}", posOpt, er)
              }
            }
            val thisVal = currScope.getLocalValuesContextUnsafe.getThisValue.get
            instantiatedFieldType
          case _ => errorCase()
        }
      case _ => errorCase()
    }
  }

  private def requireNonNullable(tpe: Type, descr: String, posOpt: Option[Position]) = {
    dealiasingCtx.dealiasType(tpe.withTypeVarsExpanded).baseTypeAssumingNoAlias match {
      case NullableType(nullatedType) =>
        er.reportError(s"$descr should not be nullable", posOpt)
        nullatedType
      case _ => tpe
    }
  }

  private def receiverIsThisPtr(currScope: Scope, receiver: Formula)
                               (using TypeParamsContext, ResolutionContext, SubtypingContext): Boolean =
    currScope.getLocalValuesContextUnsafe.getThisValue.contains(proxyStore.developDeep(receiver))

  private def instantiateTypes(typeParams: List[TypeParamInfo], typeArgs: List[Type], boundsValsSust: Map[IdValue, Formula], subtypingCtx: SubtypingContext, scope: Scope,
                               posOpt: Option[Position], ctxDescrForReportingOpt: Option[String])
                              (using typeParamsCtx: TypeParamsContext): (Map[TypeIdentifier, Type], List[Type]) = {
    val boundsTypesSubst = mutable.Map.empty[TypeIdentifier, Type]
    val instTypesB = List.newBuilder[Type]
    for ((tParam, tArgRaw) <- typeParams.zip(typeArgs)) {
      val tArgInst = instantiateType(tArgRaw, tParam.varianceOpt, scope, posOpt)
      ctxDescrForReportingOpt.foreach { ctxDescr =>
        val ub = tParam.upperBoundOpt.map(_.substitute(boundsTypesSubst, boundsValsSust))
        val lb = tParam.lowerBoundOpt.map(_.substitute(boundsTypesSubst, boundsValsSust))
        checkTypeVarResolution(tArgInst, ub, lb, posOpt, tParam.tid)
      }
      boundsTypesSubst.put(tParam.tid, tArgInst)
      instTypesB.addOne(tArgInst)
    }
    for (tParam <- typeParams.drop(typeArgs.size)) {
      val ub = tParam.upperBoundOpt.map(_.substitute(boundsTypesSubst, boundsValsSust))
      val lb = tParam.lowerBoundOpt.map(_.substitute(boundsTypesSubst, boundsValsSust))
      val tv = typeVarsCtx.newTypeVariable(tParam.tid, ub, lb, typeParamsCtx, posOpt)
      boundsTypesSubst.put(tParam.tid, tv)
      instTypesB.addOne(tv)
    }
    if (typeArgs.size > typeParams.size) {
      ctxDescrForReportingOpt.foreach { ctxDescr =>
        if (typeArgs.nonEmpty) {
          er.reportError(s"too many type parameters for $ctxDescr", posOpt)
        }
      }
    }
    (boundsTypesSubst.toMap, instTypesB.result())
  }

  def checkTypeVarResolution(tpe: Type, upperBoundOpt: Option[Type], lowerBoundOpt: Option[Type], posOpt: Option[Position], typeVarId: Identifier)(using TypeParamsContext): Unit = {
    if (resolutionCtx.isCapabilityHoldingType(tpe)) {
      er.reportError(s"type variable $typeVarId has been resolved to effect type $tpe, which is forbidden", posOpt)
    }
    upperBoundOpt.foreach { upperBound =>
      subtypingCtx.enforceIsSubtype(tpe, upperBound, s"type variable $typeVarId has been resolved to type $tpe, which violates its upper bound $upperBound", posOpt)
    }
    lowerBoundOpt.foreach { lowerBound =>
      subtypingCtx.enforceIsSubtype(lowerBound, tpe, s"type variable $typeVarId has been resolved to type $tpe, which violates its lower bound $lowerBound", posOpt)
    }
  }

  private def checkTypeParamsAreDistinct(typeParams: Iterable[TypeParamInfo], posOpt: Option[Position]): Unit = {
    val prevNames = mutable.Set.empty[TypeIdentifier]
    for (tParam <- typeParams) {
      if (!prevNames.add(tParam.tid)) {
        er.reportError(s"duplicate type parameter: ${tParam.tid}", posOpt)
      }
    }
  }

  private def typeSupertypesAsInterfaces(sig: EncapsulatedTypeSig, resolutionCtx: ResolutionContext, typeParamsCtx: TypeParamsContext): List[NamedType] =
    typeSupertypes[InterfaceSignature](sig, "interface", resolutionCtx, typeParamsCtx)

  private def typeSuperTypesAsPossiblySealedInterfaces(sig: RuntimeTypeSignature, resolutionCtx: ResolutionContext, typeParamsCtx: TypeParamsContext): List[NamedType] =
    typeSupertypes[AbstractTypeSig](sig, "interface or sealed interface", resolutionCtx, typeParamsCtx)

  private def typeSupertypes[S <: AbstractTypeSig : ClassTag](sig: RuntimeTypeSignature, superTKindDescr: String, resolutionCtx: ResolutionContext, typeParamsCtx: TypeParamsContext): List[NamedType] = {
    for (superTRaw <- sig.directSupertypes) yield {
      val superTInst = instantiateNamedType(superTRaw, Some(Covariant), sig.sigScope, sig.declPosOpt, subTIfInSuperTPos = Some(sig.id))(using typeParamsCtx)
      dealiasingCtx.dealiasType(superTInst) match {
        case superTDealiased: NamedType =>
          resolutionCtx.resolveTypeSigAs[S](superTDealiased.typeName) match {
            case Some(superTDealiasedSig) =>
              val isSealedHierarchyEdge = superTDealiasedSig.isInstanceOf[SealedInterfaceSignature]
              if (isSealedHierarchyEdge && superTDealiasedSig.visibility != sig.visibility) {
                er.reportError(s"visibility of ${sig.sigName} differs from the visibility of its sealed supertype ${superTInst.typeName}", sig.declPosOpt)
              } else if (!isSealedHierarchyEdge && !superTDealiasedSig.visibility.isAtLeastAsPermissiveAs(sig.visibility)) {
                er.reportError(s"type ${sig.sigName} is not allowed to be a subtype of ${superTDealiasedSig.sigName}, whose visibility is more restricted", sig.declPosOpt)
              }
            case None =>
              er.reportError(s"$superTKindDescr not found: ${superTDealiased.typeName}", sig.declPosOpt)
          }
        case superTDealiased =>
          er.reportError(s"$superTDealiased cannot be a supertype of ${sig.id}", sig.declPosOpt)
      }
      if (superTInst.typeName == StdLib.indexedTypeId && sig.sigName != StdLib.arrayTypeId && sig.sigName != StdLib.indexableTypeId) {
        er.reportError(s"implementation restriction: extending ${StdLib.indexedTypeId} is not allowed, use ${StdLib.indexableTypeId} instead", sig.declPosOpt)
      }
      superTInst
    }
  }

  private def expVariance(ambientVarianceOpt: Option[Variance], tParam: TypeParamInfo): Option[Variance] = (tParam, ambientVarianceOpt) match {
    case (tParam: TypeTypeParamInfo, Some(ambientVariance)) =>
      Some(tParam.variance * ambientVariance)
    case _ => None
  }

  private def checkArgumentsList(params: Iterable[(Option[IdValue], Type)], args: Iterable[(Option[Formula], Type)], ctxDescr: String, currScope: Scope, posOpt: Option[Position], argsIncludeReceiver: Boolean = false)
                                (using TypeParamsContext): mutable.Map[IdValue, Formula] = {
    val nParams = params.size
    val nArgs = args.size
    if (nParams != nArgs) {
      val reportedNParams = if argsIncludeReceiver then nParams - 1 else nParams
      val reportedNArgs = if argsIncludeReceiver then nArgs - 1 else nArgs
      er.reportError(s"$ctxDescr: wrong number of arguments (expected $reportedNParams, was $reportedNArgs)", posOpt)
    }

    // first pass: try to resolve type variables
    val subst = mutable.Map.empty[IdValue, Formula]
    for (((paramValOpt, paramTypeBeforeSubst), (argOpt, argType)) <- params.zip(args)) {
      val paramType = paramTypeBeforeSubst.substitute(Map.empty, subst)
      tryToResolveTypeVars(paramType, argType)
      paramValOpt.foreach { paramVal =>
        addToSubstIfValid(paramVal, argOpt, subst)
      }
    }

    // second pass: actually check types
    subst.clear()
    solver.onNewFrame {
      var argIdx = if argsIncludeReceiver then 0 else 1
      for (((paramValOpt, paramTypeBeforeSubst), (argValOpt, argType)) <- params.zip(args)) {
        val paramType = paramTypeBeforeSubst.substitute(Map.empty, subst)
        (argValOpt, argType, paramType) match {
          case (Some(argVal: IdValue), argType: ClosureType, paramType: ClosureType) if closuresCollectorOpt.exists(_.contains(argVal)) =>
            val isSubtypeIgnoringPurity = subtypingCtx.enforceIsSubtypeExpAct(argValOpt, argType, paramType.copy(enforcedPure = false), s"${nthArgument(argIdx)} of $ctxDescr", currScope, posOpt)
            val newArgClosureTypeOpt = typeClosureIfInWorklist(argVal)
            val purityMismatch = paramType.enforcedPure && !(newArgClosureTypeOpt match {
              case Some(newArgClosureType) => newArgClosureType.enforcedPure
              case None => argType.enforcedPure
            })
            if (purityMismatch && isSubtypeIgnoringPurity) {
              er.reportError(s"${nthArgument(argIdx)} of $ctxDescr: the closure should be pure but I cannot prove that it is", posOpt)
            }
          case _ =>
            subtypingCtx.enforceIsSubtypeExpAct(argValOpt, argType, paramType, s"${nthArgument(argIdx)} of $ctxDescr", currScope, posOpt)
            argValOpt match {
              case Some(argVal: IdValue) =>
                typeClosureIfInWorklist(argVal)
              case _ => ()
            }
        }
        paramValOpt.foreach { paramVal =>
          addToSubstIfValid(paramVal, argValOpt, subst)
          solver.takeType(paramVal, argType)
        }
        argIdx += 1
      }
    }
    subst
  }

  private def typeClosureIfInWorklist(idVal: IdValue): Option[ClosureType] = {
    var typeToReturn = Option.empty[ClosureType]
    for {
      closuresCollector <- closuresCollectorOpt
      proxiesChain = proxyStore.getIdValProxiesChain(idVal)
      closureVal <- proxiesChain.find(p => closuresCollector.contains(p))
    } {
      val closureInfo@ClosureInfo(closureParams, closureBody, closureResultType, closureBranchingInfo, closureRequiresPurity, closureTypeParamsCtx) = closuresCollector.extract(closureVal).get
      for (errorMsg <- errorMessagesForCapturedImpurities(closureBody, closureParams.map(_._1).toSet, "closure")(using closureTypeParamsCtx)) {
        closureInfo.reportImpurity(errorMsg, closureBody.getPosition, er)
      }
      val closureTyper = Typer(Some(closureInfo), dealiasingCtx, resolutionCtx, typeVarsCtx, subtypingCtx, meetJoin,
        proxyStore, typeCandidatesStore, heapVarsTypeStore, solver, typeSimplifier, absInt, globalValuesCtx, er, Some(closuresCollector))
      solver.onNewFrame {
        for ((paramVal, paramType) <- closureParams) {
          solver.takeType(paramVal, dealiasingCtx.dealiasType(paramType.withTypeVarsExpanded))
        }
        closureTyper.typeScopeInstructions(closureBody, closureBranchingInfo, ScopeKind.ClosureBody(closureResultType))(using NotInTryBody, NotInHandler, closureTypeParamsCtx)
      }
      val collectedImpurities = closureInfo.getImpurities
      val justDiscoveredPurity = !closureRequiresPurity && collectedImpurities.isEmpty
      if (justDiscoveredPurity) {
        for (idVal <- proxiesChain) {
          val scope = idVal.definingScope
          scope.directGetType(idVal) match {
            case Some(closureType: ClosureType) =>
              val pureClosureType = closureType.copy(enforcedPure = true)
              scope.unsafeDirectSaveType(idVal, pureClosureType)
              if (typeToReturn.isEmpty) {
                typeToReturn = Some(pureClosureType)
              }
            case _ => ()
          }
        }
      }
    }
    typeToReturn
  }

  private def addToSubstIfValid(paramVal: IdValue, argOpt: Option[Formula], subst: mutable.Map[IdValue, Formula])
                               (using TypeParamsContext, ResolutionContext, SubtypingContext): Unit = {
    argOpt.foreach { rawArg =>
      subst.put(paramVal, proxyStore.developNearest(rawArg))
    }
  }

  private enum TypeVarsResolMode {
    case ParamsOnly, ParamsAndArgs
  }

  private def tryToResolveTypeVars(paramType: Type, argType: Type)
                                  (using tvResolMode: TypeVarsResolMode = TypeVarsResolMode.ParamsOnly, typeParamsCtx: TypeParamsContext): Unit =
    (dealiasingCtx.dealiasType(paramType).withTypeVarsExpanded, dealiasingCtx.dealiasType(argType).withTypeVarsExpanded) match {
      case (paramType@NamedType(paramTypeName, paramTypeArgs, _), argType@NamedType(argTypeName, argTypeArgs, _)) =>
        for {
          paramTSig <- resolutionCtx.resolveTypeSigAs[RuntimeTypeSignature](paramTypeName)
          argTSig <- resolutionCtx.resolveTypeSigAs[RuntimeTypeSignature](argTypeName)
          argToParamSubst <- subtypingCtx.subToSuperSubst(argTypeName, paramTypeName)
        } do {
          val paramSubst = paramTSig.typeParams.map(_.tid).zip(paramTypeArgs).toMap
          val argsSubst = argTSig.typeParams.map(_.tid).zip(argTypeArgs).toMap
          val upcastArgsSubst = argToParamSubst.map {
            case (tParamName, tArg@NamedType(tArgName, Nil, Nil)) =>
              tParamName -> argsSubst.getOrElse(tParamName, tArg)
            case (tParamName, tArg) => tParamName -> tArg
          }
          for {
            tParam <- paramSubst.keys ++ upcastArgsSubst.keys
            paramInstantiation <- paramSubst.get(tParam)
            argInstantiation <- argsSubst.get(tParam)
          } do {
            tryToResolveTypeVars(paramInstantiation, argInstantiation)
          }
        }
      case (ClosureType(paramParams, paramRes, _), ClosureType(argParams, argRes, _)) =>
        for ((tParam, tArg) <- paramParams.zip(argParams)) {
          tryToResolveTypeVars(tParam, tArg)
        }
        tryToResolveTypeVars(paramRes, argRes)
      case (CapabilityType(paramEffectType), CapabilityType(argEffectType)) =>
        tryToResolveTypeVars(paramEffectType, argEffectType)
      case (tv: TypeVariable, argType) if !tv.isResolved =>
        tv.resolve(typeSimplifier.simplifyType(argType))
      case (tv: TypeVariable, argType) if tv.isResolved && subtypingCtx.isSubtype(tv.substitutedIfResolved, argType)(using CheckOnly) =>
        tv.remapIfNotLocked(argType)
      case (paramType, tv: TypeVariable) if tvResolMode == TypeVarsResolMode.ParamsAndArgs && !tv.isResolved =>
        tv.resolve(typeSimplifier.simplifyType(paramType))
      case _ => ()
    }

  private def preResolvePureFunCalls(instr: Instr, currScope: Scope)(using TypeParamsContext): Unit = instr.traversePreOrder {
    case invokeFunc@InvokeFunc(assigned, receiver, func, typeArgs, args, valuesSnapshot) =>
      dealiasingCtx.dealiasType(currScope.getCurrentTypeOf(proxyStore.developDeep(receiver)).withTypeVarsExpanded).baseTypeAssumingNoAlias match {
        case NamedType(tid, _, _) =>
          val argTypes = args.map(arg => currScope.getCurrentTypeOf(proxyStore.developDeep(arg)))
          resolutionCtx.resolveFunSig(tid, FunctionDescriptor(func.funId, args.size), argTypes) match {
            case ResolutionContext.FuncResolResult.Success(ownerSig, funSig) if funSig.isPure =>
              func.preResolveAsPure(funSig)
            case _ => ()
          }
        case _ => ()
      }
    case _ => ()
  }

  private def currEnvirExposesImplemOutsideClass: Boolean = executionEnvirOpt match {
    case Some(FunctionSignature(ownerName, functionName, _, _, _, _, _, FuncVisibility.Public, _, _, Some(publicSummary), _, _)) => true
    case _ => false
  }

  private def enforcePurity(f: Formula, descr: String, posOpt: Option[Position]): Unit = if (!f.isPure) {
    er.reportError(s"I cannot prove that $descr ${proxyStore.developNearest(f)} is pure", posOpt)
  }

  private def nthArgument(i: Int): String = i match {
    case 0 => "receiver"
    case 1 => "first argument"
    case 2 => "second argument"
    case 3 => "third argument"
    case i => s"${i}th argument"
  }

  private def irModif(action: => Unit): Unit = {
    if (allowWriteToIR) {
      val _ = action
    }
  }

}
