package compiler.typing.phases

import compiler.identifiers.ItId
import compiler.irs.ircorne.Formulas.{FunCall, ParamIdValue}
import compiler.irs.ircorne.IRcorne.{AssigningInstr, Scope}
import compiler.irs.ircorne.{Formulas, IRcorne, InvocationTarget}
import compiler.lang.Field.StableField
import compiler.lang.Types.PrimitiveType.{AnyType, BooleanType, NothingType, NullType, UnitType}
import compiler.lang.Types.*
import compiler.lang.{FunctionDescriptor, FunctionSignature, UserInstantiableTypeSig}
import compiler.pipeline.CompilationStep.TypeChecking
import compiler.pipeline.{CompilationStep, CompilerStep}
import compiler.program.Program
import compiler.reasoning.*
import compiler.reasoning.Solver.TimeoutConfig
import compiler.reporting.Errors.ErrorReporter
import compiler.reporting.Position
import compiler.runners.StatsCollector
import compiler.stdlib.StdLib
import compiler.typing.*
import compiler.typing.HandlerContext.NotInHandler
import compiler.typing.contexts.*
import compiler.valproxies.{BranchingInfo, ProxyStore}
import compiler.valuesconversion.GlobalValuesContext

import scala.collection.mutable

final class TypeChecker(
                         ihm: IntHandlingMode[?],
                         timeoutConfig: TimeoutConfig,
                         typeVarsCtx: TypeVariablesContext,
                         proxyStore: ProxyStore,
                         typeCandidatesStore: TypeCandidatesStore,
                         heapVarsTypeStore: HeapVarsTypeStore,
                         er: ErrorReporter,
                         statsCollectorOpt: Option[StatsCollector],
                         counterExBoxOpt: Option[CounterexampleBox],
                         handleErrors: ErrorReporter => Unit = _.displayAndTerminateIfErrors()
                       ) extends CompilerStep[(Program, SubtypingInfo), (Program, SubtypingInfo)] {

  private given CompilationStep = TypeChecking

  override def apply(input: (Program, SubtypingInfo)): (Program, SubtypingInfo) = {
    val (program, SubtypingInfo(subtypingGraph, flattenedSupertypesSubstitutions)) = input

    given globalValsCtx: GlobalValuesContext = program.globalValuesContext

    given dealiasingCtx: DealiasingContext = DealiasingContext(program.typeAliases)

    val resolCtx = ResolutionContext(program)

    Reasoning.usingFreshReasoningToolkit(ihm, timeoutConfig, dealiasingCtx, resolCtx, proxyStore, program.globalValuesContext, counterExBoxOpt, er, statsCollectorOpt) { solver =>
      SubtypingContext(subtypingGraph, flattenedSupertypesSubstitutions, dealiasingCtx, resolCtx, solver, proxyStore, globalValsCtx, er, counterExBoxOpt)
    } { (solver, subtypingCtx, simplifier, meetJoin, absInt) =>

      saveTypesOfGlobalConstants(resolCtx, proxyStore, solver, simplifier)

      for {
        ((ownerId, funDescr), func) <- program.functions
      } {
        val funSig = resolCtx.forceGetFunction(ownerId, funDescr)
        funDescr match {
          case FunctionDescriptor(StdLib.autoIteratorFunId, 0) =>
            funSig.retType.baseType match {
              case NamedType(StdLib.iteratorTypeId, List(_), Nil) => ()
              case _ =>
                er.reportError(s"method ${StdLib.autoIteratorFunId} must have return type ${StdLib.iteratorTypeId}[?] where ? stands for a single type argument", funSig.declPosOpt)
            }
          case _ => ()
        }
        if (!funSig.isSyntheticAccessor) {
          checkFunc(funSig, func, resolCtx, subtypingCtx, meetJoin, heapVarsTypeStore, solver, simplifier, absInt)
        }
      }

      typeVarsCtx.checkAllTypeVariablesHaveBeenResolved(
        Typer(None, dealiasingCtx, resolCtx, typeVarsCtx, subtypingCtx, meetJoin, proxyStore, typeCandidatesStore, heapVarsTypeStore, solver, simplifier, absInt, globalValsCtx, er, None),
        er
      )
    }

    handleErrors(er)
    input
  }

  private def saveTypesOfGlobalConstants(resolCtx: ResolutionContext, proxyStore: ProxyStore, solver: Solver, typeSimplifier: TypeSimplifier)
                                        (using globalValsCtx: GlobalValuesContext, dealiasingCtx: DealiasingContext): Unit = {

    // @formatter:off
    given TypeParamsContext = TypeParamsContext.empty
    given ResolutionContext = resolCtx
    given ProxyStore = proxyStore
    given Solver = solver
    given TypeSimplifier = typeSimplifier
    // @formatter:on

    globalValsCtx.globalScope.saveType(globalValsCtx.unitVal, UnitType)
    globalValsCtx.globalScope.saveType(globalValsCtx.nullVal, NullType)
  }

  private def checkFunc(
                         funSig: FunctionSignature,
                         func: IRcorne.Function,
                         resolCtx: ResolutionContext,
                         subtypingCtx: SubtypingContext,
                         meetJoin: MeetJoinComputer,
                         heapVarsTypeStore: HeapVarsTypeStore,
                         solver: Solver,
                         typeSimplifier: TypeSimplifier,
                         absInt: AbstractInterpreter
                       )(using globalValsCtx: GlobalValuesContext, dealiasingCtx: DealiasingContext): Unit =
    func.bodyOpt.foreach { funcBody =>

      val closuresCollector = new ClosuresCollector
      val funcTyper = Typer(Some(funSig), dealiasingCtx, resolCtx, typeVarsCtx, subtypingCtx, meetJoin,
        proxyStore, typeCandidatesStore, heapVarsTypeStore, solver, typeSimplifier, absInt, globalValsCtx, er, Some(closuresCollector))
      val ownerSig = resolCtx.resolveTypeSigAs(funSig.ownerName).get

      given TypeParamsContext = TypeParamsContext(ownerSig.typeParams ++ funSig.typeParams)

      given ResolutionContext = resolCtx

      given TypeSimplifier = typeSimplifier

      val precondInfos = funSig.precondOpt match {
        case Some(precond) =>
          val (infosIfPrecondTrue, _) = proxyStore.rawInfosFor(precond, funSig.sigScope)
          infosIfPrecondTrue
        case None => BranchingInfo.empty
      }
      solver.onNewFrame {
        ownerSig match {
          case ownerSig: UserInstantiableTypeSig =>
            ownerSig.encapsulatedFields.foreach {
              case (_, StableField(fldId, fldType, fldVal, isPublishedAsMethod, Some(initializer))) =>
                val thisVal = funSig.sigScope.getLocalValuesContextUnsafe.getThisValue.get
                val invkTarget = InvocationTarget(fldId)
                val accessorFunSig = resolCtx.forceGetFunction(ownerSig.id, FunctionDescriptor(fldId, 0))
                invkTarget.resolve(ownerSig, accessorFunSig, fldType)
                val accessorCall = FunCall(thisVal, invkTarget, List.empty, List.empty)
                solver.assertEq(accessorCall, initializer, SimplifiedType.from(fldType))
                funSig.sigScope.eMerge(accessorCall, initializer)
              case _ => ()
            }
          case _ => ()
        }
        for ((paramVal, paramType) <- funSig.paramsInclThis) {
          solver.takeType(paramVal, dealiasingCtx.dealiasType(paramType).withTypeVarsExpanded)
        }
        funcTyper.typeScopeInstructions(funcBody, precondInfos, scopeKind = ScopeKind.FuncBody(funSig.functionName, funSig.retType))(using NotInTryBody, NotInHandler)

        while (closuresCollector.nonEmpty) {
          val closureInfo@ClosureInfo(closureParams, closureBody, closureRetType, branchingInfo, requiresPurityInBody, typeParamsCtx) = closuresCollector.dequeue()
          val closureTyper = Typer(Some(closureInfo), dealiasingCtx, resolCtx, typeVarsCtx, subtypingCtx, meetJoin,
            proxyStore, typeCandidatesStore, heapVarsTypeStore, solver, typeSimplifier, absInt, globalValsCtx, er, Some(closuresCollector))
          solver.onNewFrame {
            for ((paramVal, paramType) <- closureParams) {
              solver.takeType(paramVal, dealiasingCtx.dealiasType(paramType.withTypeVarsExpanded))
            }
            closureTyper.typeScopeInstructions(closureBody, branchingInfo, ScopeKind.ClosureBody(closureRetType))(using NotInTryBody, NotInHandler, typeParamsCtx)
          }
        }
      }
    }

}
