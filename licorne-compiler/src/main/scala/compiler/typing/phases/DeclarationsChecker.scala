package compiler.typing.phases

import compiler.lang.Types.PrimitiveType.{NothingType, UnitType}
import compiler.lang.Types.TypeVariable
import compiler.lang.{ExecutionEnvironment, Types, UserInstantiableTypeSig}
import compiler.pipeline.CompilationStep.DeclarationsAnalysis
import compiler.pipeline.{CompilationStep, CompilerStep}
import compiler.program.Program
import compiler.reasoning.Solver.TimeoutConfig
import compiler.reporting.Errors.ErrorReporter
import compiler.reasoning.{CounterexampleBox, IntHandlingMode, Reasoning}
import compiler.reporting.Position
import compiler.runners.StatsCollector
import compiler.typing.HandlerContext.NotInHandler
import compiler.typing.contexts.SubtypingContext.SubtypeCheckingMode.ResolveTypeVars
import compiler.typing.{ClosureInfo, ClosuresCollector, HeapVarsTypeStore, NotInTryBody, ScopeKind, SubtypingInfo, TypeCandidatesStore, Typer}
import compiler.typing.contexts.{DealiasingContext, ResolutionContext, SubtypingContext, TypeParamsContext, TypeVariablesContext}
import compiler.valproxies.{BranchingInfo, ProxyStore}
import compiler.valuesconversion.GlobalValuesContext

import scala.collection.mutable


final class DeclarationsChecker(
                                 ihm: IntHandlingMode[?],
                                 timeoutConfig: TimeoutConfig,
                                 typeVarsCtx: TypeVariablesContext,
                                 proxyStore: ProxyStore,
                                 typeCandidatesStore: TypeCandidatesStore,
                                 heapVarsTypeStore: HeapVarsTypeStore,
                                 er: ErrorReporter,
                                 statsCollectorOpt: Option[StatsCollector],
                                 counterExBoxOpt: Option[CounterexampleBox]
                               ) extends CompilerStep[(Program, SubtypingInfo), (Program, SubtypingInfo)] {

  private given CompilationStep = DeclarationsAnalysis

  override def apply(input: (Program, SubtypingInfo)): (Program, SubtypingInfo) = {
    val (programOld, subtypingInfo@SubtypingInfo(subtypingGraph, flattenedSupertypesSubstitutions)) = input

    given globalValsCtx: GlobalValuesContext = programOld.globalValuesContext

    given dealiasingCtx: DealiasingContext = DealiasingContext(programOld.typeAliases)

    val resolCtx = ResolutionContext(programOld)

    Reasoning.usingFreshReasoningToolkit(ihm, timeoutConfig, dealiasingCtx, resolCtx, proxyStore, programOld.globalValuesContext, counterExBoxOpt, er, statsCollectorOpt) { solver =>
      SubtypingContext(subtypingGraph, flattenedSupertypesSubstitutions, dealiasingCtx, resolCtx, solver, proxyStore, globalValsCtx, er, counterExBoxOpt)
    } { (solver, subtypingCtx, simplifier, meetJoin, absInt) =>

      val closuresCollector = new ClosuresCollector
      val declTyper = Typer(None, dealiasingCtx, resolCtx, typeVarsCtx, subtypingCtx, meetJoin, proxyStore, typeCandidatesStore, heapVarsTypeStore, solver, simplifier, absInt, globalValsCtx, er, Some(closuresCollector))

      val programNew = Program(globalValsCtx,
        for ((id, interfaceSig) <- programOld.interfaces) yield {
          id -> declTyper.typeInterfaceSig(interfaceSig)
        },
        for ((id, classSig) <- programOld.classes) yield {
          id -> declTyper.typeClassSig(classSig)
        },
        for ((id, objectSig) <- programOld.objects) yield {
          id -> declTyper.typeObjectSig(objectSig)
        },
        for ((id, sealedInterfaceSig) <- programOld.sealedInterfaces) yield {
          id -> declTyper.typeSealedInterfaceSig(sealedInterfaceSig)
        },
        for ((id, dataclassSig) <- programOld.dataclasses) yield {
          id -> declTyper.typeDataclassSig(dataclassSig)
        },
        programOld.typeAliases,
        for ((id, effectSig) <- programOld.effects) yield {
          id -> declTyper.typeEffectSig(effectSig)
        },
        programOld.functions,
        programOld.fieldInitializers
      )

      val initTyper = Typer(Some(ConstructorEnvir), dealiasingCtx, resolCtx, typeVarsCtx, subtypingCtx, meetJoin, proxyStore, typeCandidatesStore, heapVarsTypeStore, solver, simplifier, absInt, globalValsCtx, er, Some(closuresCollector))
      for {
        (tid, constructorFields) <- programNew.fieldInitializers
        tSig <- resolCtx.resolveTypeSigAs[UserInstantiableTypeSig](tid)
      } {
        given tpCtx: TypeParamsContext = TypeParamsContext(tSig.typeParams)

        solver.onNewFrame {
          for ((fieldId, (fieldInitInstructions, fieldInitVal)) <- constructorFields) {
            for (instr <- fieldInitInstructions) {
              initTyper.typeInstr(instr, tSig.sigScope, BranchingInfo.empty)(using NotInTryBody, NotInHandler)
            }
            val fieldType = tSig.constructorParams.get(fieldId).orElse(tSig.encapsulatedFields.get(fieldId)).get.tpe
            val initializerType = tSig.sigScope.getCurrentTypeOf(fieldInitVal)(using proxyStore, simplifier)
            val isSubtype = subtypingCtx.enforceIsSubtype(fieldInitVal, initializerType, fieldType,
              s"initializer of field $fieldId has type $initializerType, which does not conform to its declared type $fieldType", tSig.sigScope, tSig.declPosOpt)(using summon[TypeParamsContext], declTyper)
            tSig.encapsulatedFields.get(fieldId).foreach { encapsulatedField =>
              if (!fieldType.isInstanceOf[TypeVariable] && isSubtype && !subtypingCtx.isSubtype(fieldType, initializerType)(using ResolveTypeVars) && encapsulatedField.isStable) {
                val fieldPos = fieldInitInstructions.headOption.flatMap(_.getPosition).orElse(tSig.declPosOpt)
                er.warn(s"type annotation $fieldType on field $fieldId hides its actual type $initializerType (inferred from the initializer), which might cause type checking errors at field use sites", fieldPos)
              }
            }
          }
        }
      }

      while (closuresCollector.nonEmpty) {
        val closureInfo@ClosureInfo(closureParams, closureBody, closureRetType, branchingInfo, requiresPurityInBody, typeParamsCtx) = closuresCollector.dequeue()
        val closureTyper = Typer(Some(closureInfo), dealiasingCtx, resolCtx, typeVarsCtx, subtypingCtx, meetJoin,
          proxyStore, typeCandidatesStore, heapVarsTypeStore, solver, simplifier, absInt, globalValsCtx, er, Some(closuresCollector))
        solver.onNewFrame {
          for ((paramVal, paramType) <- closureParams) {
            solver.takeType(paramVal, dealiasingCtx.dealiasType(paramType.withTypeVarsExpanded))
          }
          closureTyper.typeScopeInstructions(closureBody, branchingInfo, ScopeKind.ClosureBody(closureRetType))(using NotInTryBody, NotInHandler, typeParamsCtx)
          if (!closureRetType.isResolved) {
            er.reportError("I could not infer the return type of the closure", closureBody.getPosition)
          } else if (!closureBody.hasExited && closureRetType.withTypeVarsExpanded == UnitType) {
            er.reportError(s"missing return in non-$UnitType closure", closureBody.getPosition)
          }
        }
      }

      for {
        (tid, constructorFields) <- programNew.fieldInitializers
        tSig <- resolCtx.resolveTypeSigAs[UserInstantiableTypeSig](tid)
        tpCtx <- Some(TypeParamsContext(tSig.typeParams))
        (fieldId, (fieldInitInstructions, fieldInitVal)) <- constructorFields
      } {
        tSig.encapsulatedFields.get(fieldId).map(_.tpe) match {
          case Some(fieldType: TypeVariable) if fieldType.allTypeVariables.exists(!_.isResolved) =>
            er.reportError(s"I could not infer type of field $fieldId", fieldInitInstructions.lastOption.flatMap(_.getPosition).orElse(tSig.declPosOpt))
          case _ => ()
        }
      }

      er.displayAndTerminateIfErrors()
      (programNew, subtypingInfo)
    }
  }

  private object ConstructorEnvir extends ExecutionEnvironment {
    override def expectedResultType: Types.Type = NothingType

    override def reportImpurity(msg: String, posOpt: Option[Position], er: ErrorReporter)(using CompilationStep): Unit = {
      er.reportError(msg, posOpt)
    }
  }

}
