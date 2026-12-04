package compiler.typing.contexts

import compiler.datastructures.Graph
import compiler.identifiers.TypeIdentifier
import compiler.irs.ircorne.Formulas
import compiler.irs.ircorne.Formulas.{BoolConst, CharConst, Formula, IntConst, IntermediateIdValue}
import compiler.irs.ircorne.IRcorne.Scope
import compiler.lang.Types.*
import compiler.lang.Types.PrimitiveType.*
import compiler.lang.Variance.*
import compiler.lang.{RuntimeTypeSignature, TypeParamInfo, TypeTypeParamInfo}
import compiler.pipeline.CompilationStep
import compiler.reasoning.FormulasSimplification.simplifyFormula
import compiler.reporting.Errors.ErrorReporter
import compiler.reporting.Position
import compiler.reasoning.{CounterexampleBox, MeetJoinComputer, Solver}
import compiler.stdlib.StdLib
import compiler.typing.Typer
import compiler.typing.contexts.SubtypingContext.DowncastTargetCheckResult.{CanDowncast, CannotDowncast}
import compiler.typing.contexts.SubtypingContext.SubtypeCheckingMode.{CheckOnly, ResolveTypeVars}
import compiler.typing.contexts.SubtypingContext.{DowncastTargetCheckResult, SubtypeCheckingMode, SupertypesSubst, logicalImplies}
import compiler.util.{SeqSet, mapVals}
import compiler.valproxies.ProxyStore
import compiler.valuesconversion.GlobalValuesContext

import scala.collection.mutable

final class SubtypingContext(
                              subtypingGraph: Graph[TypeIdentifier],
                              flattenedSupertypesSubstitutions: SupertypesSubst,
                              dealiasingCtx: DealiasingContext,
                              resolutionCtx: ResolutionContext,
                              solver: Solver,
                              proxyStore: ProxyStore,
                              globalValuesContext: GlobalValuesContext,
                              er: ErrorReporter,
                              counterExBoxOpt: Option[CounterexampleBox]
                            )(using CompilationStep) {

  private given DealiasingContext = dealiasingCtx

  private given ResolutionContext = resolutionCtx

  private given GlobalValuesContext = globalValuesContext

  import globalValuesContext.itValue

  def subToSuperSubst(subT: TypeIdentifier, superT: TypeIdentifier): Option[Map[TypeIdentifier, Type]] = {
    if subT == superT then resolutionCtx.resolveTypeSigAs[RuntimeTypeSignature](subT).map {
      _.typeParams.map {
        case TypeTypeParamInfo(tid, variance, upperBounds, lowerBounds) =>
          tid -> NamedType(tid, List.empty, List.empty)
      }.toMap
    } else for {
      subTSupers <- flattenedSupertypesSubstitutions.get(subT)
      superSubst <- subTSupers.get(superT)
    } yield superSubst
  }

  def isEnumCaseOf(subId: TypeIdentifier, superId: TypeIdentifier): Boolean =
    subToSuperSubst(subId, superId).isDefined

  def checkDowncastTarget(originalType: Type, targetId: TypeIdentifier, acceptTypeParamTarget: Boolean)(using tpCtx: TypeParamsContext, meetJoin: MeetJoinComputer): DowncastTargetCheckResult = {

    def checkMultipleTypes(types: SeqSet[Type]): DowncastTargetCheckResult = {
      val targets =
        types.map(checkDowncastTarget(_, targetId, acceptTypeParamTarget))
          .flatMap(_.asOption)
          .map(_.asRefinedType)
          .groupBy(_.baseType)
          .mapVals(refinedTypes => meetJoin.joinPredicates(refinedTypes.toSeq.map(_.predicateAsSetOfConjuncts)))
      targets.size match {
        case 0 => CannotDowncast(s"no valid downcast target found for source type $originalType")
        case 1 =>
          val (baseType, rawPred) = targets.head
          val simplifiedPred = simplifyFormula(rawPred)
          CanDowncast(if simplifiedPred == BoolConst(true) then baseType else RefinedType(baseType, simplifiedPred))
        case _ => CannotDowncast(s"ambiguous downcast target for source type $originalType: candidates are: ${targets.mkString(", ")}")
      }
    }

    if targetId == StdLib.arrayTypeId
    then CannotDowncast(s"implementation restriction: type tests against type ${StdLib.arrayTypeId} are not supported")
    else dealiasingCtx.dealiasType(originalType).withTypeVarsExpanded match {
      case NullableType(nullatedType) => checkDowncastTarget(nullatedType, targetId, acceptTypeParamTarget)
      case UnionType(types) => checkMultipleTypes(types)
      case IntersectionType(types) => checkMultipleTypes(types)
      case TernaryType(cond, left, right) => checkMultipleTypes(SeqSet(left, right))
      case RefinedType(baseType, predicate) => checkDowncastTarget(baseType, targetId, acceptTypeParamTarget) match {
        case CanDowncast(tpe) => CanDowncast(RefinedType(tpe, predicate))
        case cannot: CannotDowncast => cannot
      }
      case tpe if tpCtx.isTypeParam(tpe) =>
        if acceptTypeParamTarget then CanDowncast(tpe)
        else CannotDowncast("type tests against type parameters are not supported")
      case AnyType =>
        resolutionCtx.resolveTypeSigAs[RuntimeTypeSignature](targetId) match {
          case None =>
            CannotDowncast(s"type $targetId not found")
          case Some(tSig) if tSig.typeParams.isEmpty =>
            CanDowncast(NamedType(targetId, List.empty, List.empty))
          case Some(_) =>
            CannotDowncast(s"downcasting $AnyType against a parametrized type is not supported")
        }
      case NamedType(originId, originTypeArgs, Nil) =>
        resolutionCtx.resolveTypeSigAs[RuntimeTypeSignature](targetId) match {
          case None =>
            CannotDowncast(s"type $targetId not found")
          case Some(targetSig) =>
            subToSuperSubst(targetId, originId) match {
              case None => CannotDowncast(s"$targetId does not subtype $originId")
              case Some(targetToOrigSubst) =>
                val origSig = resolutionCtx.resolveTypeSigAs[RuntimeTypeSignature](originId).get
                val siteSubst = origSig.typeParams.map(_._1).zip(originTypeArgs).toMap
                val newTargetSubstB = Map.newBuilder[TypeIdentifier, Type]
                for ((tInOrig, tInTarget) <- targetToOrigSubst) {
                  tInTarget match {
                    case NamedType(tInTarget, Nil, Nil) =>
                      for {
                        varianceInOrig <- origSig.varianceOf(tInOrig)
                        varianceInTarget <- targetSig.varianceOf(tInTarget)
                        if varianceInOrig == varianceInTarget
                      } do {
                        newTargetSubstB.addOne(tInTarget -> siteSubst.apply(tInOrig))
                      }
                    case _ => ()
                  }
                }
                val newTargetSubst = newTargetSubstB.result()
                val uncoveredTypeParams = targetSig.typeParams.map(_._1).toSet -- newTargetSubst.keySet
                if (uncoveredTypeParams.isEmpty) {
                  CanDowncast(targetSig.toType(newTargetSubst))
                } else {
                  CannotDowncast(s"I cannot infer type argument(s) for type parameter(s) ${uncoveredTypeParams.mkString(", ")} of tested type $targetId")
                }
            }
        }
      case _ =>
        CannotDowncast(s"tested type $originalType cannot be downcast")
    }
  }

  // TODO memoize? But we need to take smartcasts into account
  def isSubtype(subT: Type, superT: Type)(using mode: SubtypeCheckingMode, typeParamsCtx: TypeParamsContext): Boolean = (expandNullables(subT), expandNullables(superT)) match {
    case (subT, superT) if subT == superT => true
    case (NothingType, _) => true
    case (_, UnionType(types)) if types.contains(AnyType) && types.contains(NullType) => true
    case (tv: TypeVariable, superT) =>
      if (tv.isResolved) {
        tv.lock()
        isSubtype(tv.substitutedIfResolved, superT)
      } else if (mode == ResolveTypeVars) {
        tv.resolve(superT)
        tv.lock()
        true
      } else false
    case (subT, tv: TypeVariable) =>
      if (tv.isResolved) {
        tv.lock()
        isSubtype(subT, tv.substitutedIfResolved)
      } else if (mode == ResolveTypeVars) {
        tv.resolve(subT)
        // do NOT lock: it's OK if the type gets widened later
        true
      } else false
    case (_, UnitType) => true
    case (IntersectionType(subtypes), superT) =>
      subtypes.exists(isSubtype(_, superT))
    case (subT, IntersectionType(supertypes)) =>
      supertypes.forall(isSubtype(subT, _))
    case (UnionType(subtypes), superT) =>
      subtypes.forall(isSubtype(_, superT))
    case (subT, UnionType(supertypes)) =>
      supertypes.exists(isSubtype(subT, _))
    case (TernaryType(subCond, subLeft, subRight), TernaryType(superCond, superLeft, superRight)) if solver.canProveEquivalence(subCond, superCond) =>
      isSubtype(subLeft, superLeft) && isSubtype(subRight, superRight)
    case (TernaryType(cond, left, right), superT) =>
      lazy val isLeft = solver.canProve(cond)
      lazy val isRight = solver.canDisprove(cond)
      lazy val leftIsSubtype = isSubtype(left, superT)
      lazy val rightIsSubtype = isSubtype(right, superT)
      isLeft && leftIsSubtype || isRight && rightIsSubtype || leftIsSubtype && rightIsSubtype
    case (subT, TernaryType(cond, left, right)) =>
      lazy val isLeft = solver.canProve(cond)
      lazy val isRight = solver.canDisprove(cond)
      lazy val leftIsSubtype = isSubtype(subT, left)
      lazy val rightIsSubtype = isSubtype(subT, right)
      isLeft && leftIsSubtype || isRight && rightIsSubtype || leftIsSubtype && rightIsSubtype
    case (subT@NamedType(subTId, _, _), superT) if dealiasingCtx.isNonOpaqueTypeAlias(subTId) =>
      isSubtype(dealiasingCtx.dealiasTypeShallow(subT), superT)
    case (subT, superT@NamedType(superTId, _, _)) if dealiasingCtx.isNonOpaqueTypeAlias(superTId) =>
      isSubtype(subT, dealiasingCtx.dealiasTypeShallow(superT))
    case (subT: RefinedType, superT: RefinedType) =>
      val RefinedType(subBaseType, subPredicate) = subT.flattenedRefinement
      val RefinedType(superBaseType, superPredicate) = superT.flattenedRefinement
      isSubtype(subBaseType, superBaseType) && solver.canProveImplication(subPredicate, superPredicate)
    case (subT: NamedType, superT: NamedType) if isSubtype(subT, superT) => true
    case (subT: RefinedType, superT) => isSubtype(subT, superT.asRefinedType)
    case (subT, superT: RefinedType) => isSubtype(subT.asRefinedType, superT)
    case (IntType, DoubleType) => true
    case (IntRangeType(_, _), IntType | DoubleType) => true
    case (IntRangeType(subLbOpt, subUbOpt), IntRangeType(superLbOpt, superUbOpt)) =>
      superLbOpt.forall(superLb => subLbOpt.exists(subLb => solver.canProveLeq(superLb, subLb)))
        && superUbOpt.forall(superUb => subUbOpt.exists(subUb => solver.canProveLeq(subUb, superUb)))
    case (ClosureType(subParams, subResult, subIsEnforcedPure), ClosureType(superParams, superResult, superIsEnforcedPure)) =>
      val purityMatches = logicalImplies(superIsEnforcedPure, subIsEnforcedPure)
      val paramListSizeMatches = subParams.size == superParams.size
      val paramsMatch = subParams.zip(superParams).forall((subP, superP) => isSubtype(superP, subP))
      val resultMatches = isSubtype(subResult, superResult)
      purityMatches && paramListSizeMatches && paramsMatch && resultMatches
    case (subT, AnyType) if subT != NullType && !typeParamsCtx.isTypeParam(subT) => true
    case (subT, superT@NamedType(superTId, Nil, Nil)) if dealiasingCtx.isOpaqueTypeAlias(superTId) =>
      isSubtype(subT, dealiasingCtx.dealiasType(superT, dealiasOpaque = true))
    case (subT@NamedType(subTId, Nil, Nil), superT) if dealiasingCtx.isOpaqueTypeAlias(subTId) =>
      isSubtype(dealiasingCtx.dealiasType(subT, dealiasOpaque = true), superT)
    case (subT, superT) =>
      val subTE = expandIfTypeParam(_.upperBoundOpt)(subT)
      val superTE = expandIfTypeParam(_.lowerBoundOpt)(superT)
      subTE != subT && isSubtype(subTE, superT) || superTE != superT && isSubtype(subT, superTE)
  }

  private def expandNullables(tpe: Type): Type = tpe match {
    case NullableType(nullatedType) => UnionType(nullatedType, NullType)
    case tpe => tpe
  }

  def isSubtype(subject: Formula, subT: Type, superT: Type, scope: Scope)(using mode: SubtypeCheckingMode, typeParamsCtx: TypeParamsContext, typer: Typer, dealiasingCtx: DealiasingContext): Boolean =
    isSubtype(subT, superT) || canProveHasType(subject, subT, superT, scope)

  def canProveEquivalence(type1: Type, type2: Type)(using TypeParamsContext): Boolean = {
    given SubtypeCheckingMode = CheckOnly

    isSubtype(type1, type2) && isSubtype(type2, type1)
  }

  def canProveHasType(subject: Formula, knownTypeRaw: Type, targetTypeRaw: Type, scope: Scope)
                     (using typeParamsCtx: TypeParamsContext, typer: Typer, dealiasingCtx: DealiasingContext): Boolean = solver.onNewFrame {
    given SubtypeCheckingMode = CheckOnly

    val knownType = expandIfTypeParam(_.upperBoundOpt)(expandNullables(dealiasingCtx.dealiasType(knownTypeRaw, dealiasOpaque = true)))
    val targetType = expandIfTypeParam(_.lowerBoundOpt)(expandNullables(dealiasingCtx.dealiasType(targetTypeRaw, dealiasOpaque = true)))
    for (t <- knownType.breakdownIfIntersection) {
      val tRefined = dealiasingCtx.dealiasType(t.withTypeVarsExpanded, dealiasOpaque = true).withTypeVarsExpanded.asRefinedType
      solver.takeType(subject, tRefined)
      sendCtxInfoToSolver(List(tRefined.predicate), scope)
    }
    sendCtxInfoToSolver(targetType.formulaDependencies, scope)
    dealiasingCtx.dealiasType(targetType.withTypeVarsExpanded, dealiasOpaque = true).withTypeVarsExpanded match {
      case IntRangeType(lowerBoundOpt, upperBoundOpt) =>
        // pass the types of all subformulas of the predicate to the solver
        lowerBoundOpt.foreach { lb =>
          typer.typeFormula(lb, scope, None, suspendReporting = true)
        }
        upperBoundOpt.foreach { ub =>
          typer.typeFormula(ub, scope, None, suspendReporting = true)
        }
        isSubtype(knownType, IntType)
          && lowerBoundOpt.forall { lb =>
          solver.canProveLeq(lb, subject)
            || proxyStore.developNearestOpt(subject).exists(subjectProxy => solver.canProveLeq(lb, subjectProxy))
            || proxyStore.developDeepOpt(subject).exists(subjectProxy => solver.canProveLeq(lb, subjectProxy))
        } && upperBoundOpt.forall { ub =>
          solver.canProveLeq(subject, ub)
            || proxyStore.developNearestOpt(subject).exists(subjectProxy => solver.canProveLeq(subjectProxy, ub))
            || proxyStore.developDeepOpt(subject).exists(subjectProxy => solver.canProveLeq(subjectProxy, ub))
        }
      case refinedType: RefinedType =>
        val RefinedType(baseType, predicate) = refinedType.flattenedRefinement
        // pass the types of all subformulas of the predicate to the solver
        typer.typeFormula(predicate, scope, None, suspendReporting = true)
        isSubtype(knownType, baseType) && (
          solver.canProve(predicate.substitute(itValue, subject))
            || proxyStore.developDeepOpt(subject).exists(proxy => solver.canProve(predicate.substitute(itValue, proxy))))
      case UnionType(types) =>
        types.exists(canProveHasType(subject, knownType, _, scope))
      case TernaryType(cond, left, right) =>
        lazy val isLeft = solver.canProve(cond)
        lazy val isRight = solver.canDisprove(cond)
        lazy val canProveLeft = canProveHasType(subject, knownType, left, scope)
        lazy val canProveRight = canProveHasType(subject, knownType, right, scope)
        isLeft && canProveLeft || isRight && canProveRight || canProveLeft && canProveRight
      case IntersectionType(types) =>
        types.forall(canProveHasType(subject, knownType, _, scope))
      case _ => false
    }
  }

  private def sendCtxInfoToSolver(formulas: Iterable[Formula], scope: Scope)(using tpCtx: TypeParamsContext, typer: Typer, dealiasingCtx: DealiasingContext): Unit = {
    val formulasWorklist = mutable.Queue.empty[Formula]
    val alreadyAddedFormulas = mutable.Set.empty[Formula]

    def pushFormula(f: Formula): Unit = {
      if (alreadyAddedFormulas.add(f)) {
        formulasWorklist.enqueue(f)
      }
    }

    for (f <- formulas) {
      f.traversePreOrder { sf =>
        pushFormula(sf)
      }
    }
    while (formulasWorklist.nonEmpty) {
      val f = formulasWorklist.dequeue()
      val tpe = typer.typeFormula(f, scope, None, suspendReporting = true)
      solver.takeType(f, tpe)
      for (dep <- tpe.formulaDependencies) {
        dep.traversePreOrder { sf =>
          pushFormula(sf)
        }
      }
    }
  }

  private def isSubtype(subT: NamedType, superT: NamedType)(using mode: SubtypeCheckingMode, typeParamsCtx: TypeParamsContext): Boolean = {
    val NamedType(subTId, subTTypeArgs, subTArgs) = subT
    val NamedType(superTId, superTTypeArgs, superTArgs) = superT
    subTArgs.isEmpty && superTArgs.isEmpty && (subToSuperSubst(subTId, superTId) match {
      case None => false
      case Some(subToSuperParamsSubst) =>
        (resolutionCtx.resolveTypeSigAs[RuntimeTypeSignature](subTId), resolutionCtx.resolveTypeSigAs[RuntimeTypeSignature](superTId)) match {
          case (Some(subTSig), Some(superTSig)) =>
            val subTSubst = subTSig.typeParams.zip(subTTypeArgs).toMap
            val subst = Map.from(
              for ((paramInSuper, argInSuper) <- subToSuperParamsSubst) yield
                paramInSuper -> (argInSuper match {
                  case NamedType(argInSuperId, Nil, Nil) =>
                    subTSubst.find((tParam, tArg) => tParam.tid == argInSuperId) match {
                      case Some(_, tArg) => tArg
                      case None => argInSuper
                    }
                  case argInSuper =>
                    argInSuper.substitute(subTSubst.map((ttpi, tpe) => ttpi.tid -> tpe), Map.empty)
                })
            )
            superTTypeArgs.zip(superTSig.typeParams).forall { (expTypeArg, tParam) =>
              val actTypeArg = subst.apply(tParam.tid)
              tParam.variance match {
                case Invariant => isSubtype(actTypeArg, expTypeArg) && isSubtype(expTypeArg, actTypeArg)
                case Covariant => isSubtype(actTypeArg, expTypeArg)
                case Contravariant => isSubtype(expTypeArg, actTypeArg)
              }
            }
          case _ => false
        }
    })
  }

  private def expandIfTypeParam(expFunc: TypeParamInfo => Option[Type])(tpe: Type)(using tpCtx: TypeParamsContext): Type = tpe match {
    case NamedType(typeName, typeArgs, args) => tpCtx.resolve(typeName) match {
      case Some(typeParam) => expFunc(typeParam) match {
        case Some(exp) => expandIfTypeParam(expFunc)(exp)
        case None => tpe
      }
      case None => tpe
    }
    case _ => tpe
  }

  def enforceIsSubtype(subT: Type, superT: Type, msg: => String, posOpt: Option[Position])(using TypeParamsContext): Boolean = {
    given SubtypeCheckingMode = ResolveTypeVars

    val isSubt = isSubtype(subT, superT)
    if (!isSubt) {
      er.reportError(msg, posOpt)
    }
    isSubt
  }

  def enforceIsSubtype(subject: Formula, subT: Type, superT: Type, msg: => String, scope: Scope, posOpt: Option[Position])(using TypeParamsContext, Typer, DealiasingContext): Boolean = {
    given SubtypeCheckingMode = ResolveTypeVars

    val isSubT = isSubtype(subject, subT, superT, scope)
    if (!isSubT) {
      er.reportError(msg, posOpt)
    }
    isSubT
  }

  def enforceIsSubtypeExpAct(subT: Type, superT: Type, posDescr: String, posOpt: Option[Position])(using TypeParamsContext): Boolean = {
    given SubtypeCheckingMode = ResolveTypeVars

    counterExBoxOpt.foreach(_.reinitialize())
    val unstabilityCollector = mutable.LinkedHashSet.empty[Formula]
    lazy val subTDev = developTypeDepsForErrorMsg(subT.withTypeVarsExpanded, unstabilityCollector)
    lazy val superTDev = developTypeDepsForErrorMsg(superT.withTypeVarsExpanded, unstabilityCollector)
    enforceIsSubtype(dealiasingCtx.dealiasType(subT, dealiasOpaque = true), dealiasingCtx.dealiasType(superT, dealiasOpaque = true), s"$posDescr: expected $superTDev, found $subTDev" ++ mkUnstabilityMsg(unstabilityCollector) ++ counterexampleMessage(), posOpt)
  }

  def enforceIsSubtypeExpAct(subject: Formula, subT: Type, superT: Type, posDescr: String, scope: Scope, posOpt: Option[Position])
                            (using TypeParamsContext, Typer, DealiasingContext): Boolean = {
    counterExBoxOpt.foreach(_.reinitialize())

    val unstabilityCollector = mutable.LinkedHashSet.empty[Formula]
    lazy val subTDev = developTypeDepsForErrorMsg(subT.withTypeVarsExpanded, unstabilityCollector)
    lazy val superTDev = developTypeDepsForErrorMsg(superT.withTypeVarsExpanded, unstabilityCollector)

    def toStringAlongSubT(f: Formula): String = f match {
      case f: (IntConst | CharConst) => f.toString
      case f => s"$f : $subTDev"
    }

    lazy val foundDescr = subject match {
      case subject: IntermediateIdValue =>
        proxyStore.developNearestOpt(subject) match {
          case Some(proxy) if proxy.isPure => toStringAlongSubT(proxy)
          case _ => subTDev.toString
        }
      case subject => toStringAlongSubT(subject)
    }
    enforceIsSubtype(subject, subT, superT, s"$posDescr: expected $superTDev, found $foundDescr" ++ mkUnstabilityMsg(unstabilityCollector) ++ counterexampleMessage(), scope, posOpt)
  }

  def enforceIsSubtypeExpAct(subjectOpt: Option[Formula], subT: Type, superT: Type, posDescr: String, scope: Scope, posOpt: Option[Position])
                            (using TypeParamsContext, Typer, DealiasingContext): Boolean = subjectOpt match {
    case Some(subject) => enforceIsSubtypeExpAct(subject, subT, superT, posDescr, scope, posOpt)
    case None => enforceIsSubtypeExpAct(subT, superT, posDescr, posOpt)
  }

  def checkBounds(tParam: TypeParamInfo, tArg: Type)(using TypeParamsContext): Boolean = {
    given SubtypeCheckingMode = CheckOnly

    tParam.lowerBoundOpt.forall(lb => isSubtype(lb, tArg))
      && tParam.upperBoundOpt.forall(ub => isSubtype(tArg, ub))
  }

  private def developTypeDepsForErrorMsg(tpe: Type, unstabilityCollector: mutable.LinkedHashSet[Formula]): Type = tpe.withDependenciesTransformed { dep =>
    proxyStore.developNearestOpt(dep).orElse {
      val devOpt = proxyStore.developNearestOpt(dep, bypassPurityChecks = true)
      devOpt.foreach { devDep =>
        unstabilityCollector.add(findMinimalUnstable(devDep).getOrElse(devDep))
      }
      devOpt
    }.getOrElse(dep)
  }

  private def findMinimalUnstable(formula: Formula): Option[Formula] = {

    def isStable(f: Formula): Boolean =
      proxyStore.developNearestOpt(f) == proxyStore.developNearestOpt(f, bypassPurityChecks = true)

    formula.children.iterator.map(findMinimalUnstable).find(_.isDefined).flatten.orElse {
      Option.when(!isStable(formula)) {
        formula
      }
    }
  }

  private def mkUnstabilityMsg(unstabilityCollector: mutable.LinkedHashSet[Formula]): String =
    if unstabilityCollector.isEmpty then ""
    else s" (where I am unable to prove the stability of the following values: ${unstabilityCollector.mkString(", ")})"

  private def counterexampleMessage(): String = counterExBoxOpt.flatMap(_.describe) match {
    case Some(msg) if msg.nonEmpty => s". Counter-example: $msg"
    case _ => ""
  }

}

object SubtypingContext {

  type SupertypesSubst = mutable.SeqMap[TypeIdentifier, mutable.SeqMap[TypeIdentifier, Map[TypeIdentifier, Type]]]

  enum DowncastTargetCheckResult {
    case CanDowncast(tpe: Type)
    case CannotDowncast(reason: String)

    def asOption: Option[Type] = this match {
      case CanDowncast(tpe) => Some(tpe)
      case CannotDowncast(reason) => None
    }

    def isPositive(tpe: Type): Boolean = this match {
      case CanDowncast(actType) => actType == tpe
      case CannotDowncast(reason) => false
    }

  }

  enum SubtypeCheckingMode {
    case CheckOnly, ResolveTypeVars
  }

  private def logicalImplies(p: Boolean, q: Boolean) = !p || q

}
