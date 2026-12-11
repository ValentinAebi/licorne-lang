package compiler.typing.phases

import compiler.backend.Erasure
import compiler.identifiers.TypeIdentifier
import compiler.irs.ircorne.Formulas.IdValue
import compiler.lang.Overridability.Abstract
import compiler.lang.Types.{NamedType, Type}
import compiler.lang.{AbstractTypeSig, FunctionSignature, Keyword, Overridability, RuntimeTypeSignature}
import compiler.pipeline.CompilationStep.OverridesAnalysis
import compiler.pipeline.{CompilationStep, CompilerStep}
import compiler.program.Program
import compiler.reasoning.Solver.TimeoutConfig
import compiler.reporting.Errors.ErrorReporter
import compiler.reasoning.{CounterexampleBox, IntHandlingMode, Reasoning, Solver}
import compiler.runners.StatsCollector
import compiler.typing.contexts.SubtypingContext.SubtypeCheckingMode.CheckOnly
import compiler.typing.{OverridesStore, SubtypingInfo}
import compiler.typing.contexts.SubtypingContext.SupertypesSubst
import compiler.typing.contexts.{DealiasingContext, ResolutionContext, SubtypingContext, TypeParamsContext}
import compiler.valproxies.ProxyStore
import compiler.valuesconversion.GlobalValuesContext

import scala.collection.mutable

final class OverridesChecker(
                              ihm: IntHandlingMode[?],
                              timeoutConfig: TimeoutConfig,
                              proxyStore: ProxyStore,
                              overridesStore: OverridesStore,
                              er: ErrorReporter,
                              statsCollectorOpt: Option[StatsCollector],
                              counterExBoxOpt: Option[CounterexampleBox],
                              handleErrors: ErrorReporter => Unit = _.displayAndTerminateIfErrors()
                            ) extends CompilerStep[(Program, SubtypingInfo), (Program, SubtypingInfo)] {

  private given CompilationStep = OverridesAnalysis

  override def apply(input: (Program, SubtypingInfo)): (Program, SubtypingInfo) = {
    val (program, SubtypingInfo(subtypingGraph, flattenedSubtypingMaps)) = input

    given globalValsCtx: GlobalValuesContext = program.globalValuesContext

    val dealiasingCtx = DealiasingContext(program.typeAliases)
    val resolCtx = ResolutionContext(program, er)
    Reasoning.usingFreshSolver(ihm, timeoutConfig, dealiasingCtx, resolCtx, globalValsCtx, proxyStore, counterExBoxOpt, er, statsCollectorOpt) { solver =>
      val resolutionCtx = ResolutionContext(program, er)
      val subtypingCtx = SubtypingContext(subtypingGraph, flattenedSubtypingMaps, dealiasingCtx, resolutionCtx, solver, proxyStore, globalValsCtx, er, counterExBoxOpt)
      analyzeOverrides(flattenedSubtypingMaps, resolutionCtx, subtypingCtx, dealiasingCtx, solver)
    }

    handleErrors(er)
    input
  }

  private def analyzeOverrides(flattenedSupertypesSubstitutions: SupertypesSubst, resolutionCtx: ResolutionContext, subtypingCtx: SubtypingContext, dealiasingCtx: DealiasingContext, solver: Solver): Unit = {
    for {
      (subT, subTSupertypes) <- flattenedSupertypesSubstitutions
      (superT, typeTypeParamsSubst) <- subTSupertypes
    } {
      val subTSig = resolutionCtx.resolveTypeSig(subT).get
      val superTSig = resolutionCtx.resolveTypeSig(superT).get
      (subTSig, superTSig) match {
        case (subTSig: RuntimeTypeSignature, superTSig: RuntimeTypeSignature) =>
          for ((funDescr, superFunSig@FunctionSignature(_, _, superFunTypeParams, superFunParams, superFunPrecondOpt, superFunRetType, _, superFunVisibility, superFunOverridability, superFunPurity, _, superFunDeclPosOpt, _)) <- superTSig.functions) {
            subTSig.functions.get(funDescr) match {
              case None if subTSig.isInstanceOf[AbstractTypeSig] => ()
              case None =>
                if (superFunOverridability == Overridability.Abstract && !subTSupertypes.exists { (subSuperTid, _) =>
                  resolutionCtx.resolveTypeSigAs[RuntimeTypeSignature](subSuperTid).get.functions.exists((subSuperFunDescr, subSuperFunSig) => subSuperFunDescr == funDescr && subSuperFunSig.overridability != Abstract)
                    && flattenedSupertypesSubstitutions.get(subSuperTid).exists(_.keySet.contains(superT))
                }) {
                  er.reportError(s"$subT does not implement method $funDescr declared in its supertype $superT", subTSig.declPosOpt)
                }
              case Some(subFunSig@FunctionSignature(_, _, subFunTypeParams, subFunParams, subFunPrecondOpt, subFunRetType, _, subFunVisibility, subFunOverridability, subFunPurity, subFunPublicBodySummaryOpt, subFunDeclPosOpt, _)) =>
                if (superFunOverridability == Overridability.Final) {
                  er.reportError(s"cannot override final method $funDescr defined in $superT", subFunDeclPosOpt)
                } else {
                  overridesStore.saveOverride(subFunSig, superFunSig)
                }
                if (subFunPublicBodySummaryOpt.isDefined) {
                  er.reportError(s"@${Keyword.Public} is not allowed on override method ${funDescr.funId} (it overrides method ${funDescr.funId} in ${superT})", subFunDeclPosOpt)
                }
                val typeParamsLenMatch = subFunTypeParams.size == superFunTypeParams.size
                val paramsLenMatch = subFunParams.size == superFunParams.size
                if (!typeParamsLenMatch) {
                  er.reportError(s"length of type parameters list in method $funDescr in $subT does not match its length in its supertype $superT", subFunDeclPosOpt)
                }
                if (!paramsLenMatch) {
                  er.reportError(s"length of parameters list in method $funDescr in $subT does not match its length in its supertype $superT", subFunDeclPosOpt)
                }
                if (typeParamsLenMatch && paramsLenMatch) {
                  val funTypeParamsSubst = mutable.Map.empty[TypeIdentifier, Type]
                  val (_, fullTypeParamsCtx) = TypeParamsContext.processTypeParamsAccumulating(TypeParamsContext(subTSig.typeParams), superFunTypeParams zip subFunTypeParams) { (superFunTp, subFunTp) =>

                    def mkErrorMsg(upOrLow: String): String =
                      s"$upOrLow bound of type parameter ${subFunTp.tid} of function $funDescr in $subT does not conform to the signature of the overridden function in $superT"

                    subFunTp.upperBoundOpt.foreach { subFunUpperBound =>
                      superFunTp.upperBoundOpt match {
                        case Some(superFunUpperBound) =>
                          subtypingCtx.enforceIsSubtype(superFunUpperBound, subFunUpperBound, mkErrorMsg("upper"), subFunDeclPosOpt)
                        case None =>
                          er.reportError(mkErrorMsg("upper"), subFunDeclPosOpt)
                      }
                    }
                    subFunTp.lowerBoundOpt.foreach { subFunLowerBound =>
                      superFunTp.lowerBoundOpt match {
                        case Some(superFunLowerBound) =>
                          subtypingCtx.enforceIsSubtype(subFunLowerBound, superFunLowerBound, mkErrorMsg("lower"), subFunDeclPosOpt)
                        case None =>
                          er.reportError(mkErrorMsg("lower"), subFunDeclPosOpt)
                      }
                    }
                    funTypeParamsSubst.addOne(superFunTp.tid -> NamedType(subFunTp.tid, List.empty, List.empty))
                    subFunTp
                  }
                  val typeParamsSubst = typeTypeParamsSubst ++ funTypeParamsSubst
                  val valsSubst = mutable.Map.empty[IdValue, IdValue]
                  val superTSubst = superTSig.toType(typeParamsSubst)
                  for (((subParamVal, subParamType), (superParamVal, superParamTypeRaw)) <- subFunParams.tail zip superFunParams.tail) {
                    val superParamTypeSubst = superParamTypeRaw.substitute(typeParamsSubst, valsSubst.toMap)
                    val subParamTypeErased = Erasure.getRuntimeType(subParamType)(using fullTypeParamsCtx, dealiasingCtx)
                    val superParamTypeErased = Erasure.getRuntimeType(superParamTypeSubst)(using fullTypeParamsCtx, dealiasingCtx)
                    if (subParamTypeErased != superParamTypeErased) {
                      er.reportError(s"type mismatch on parameter ${subParamVal.name} of method $funDescr: " +
                        s"erased type is $subParamTypeErased but should be $superParamTypeErased since the method overrides $funDescr in $superTSubst", subFunDeclPosOpt)
                    } else if (!subtypingCtx.isSubtype(superParamTypeSubst, subParamType)(using CheckOnly, fullTypeParamsCtx)) {
                      er.reportError(s"type mismatch on parameter ${subParamVal.name} of method $funDescr: " +
                        s"declared type $subParamType is not a supertype of the type $superParamTypeSubst of the corresponding parameter in the overridden method $funDescr in $superT", subFunDeclPosOpt)
                    }
                    valsSubst(superParamVal) = subParamVal
                  }
                  val expectedRetType = superFunRetType.substitute(typeParamsSubst, valsSubst.toMap)
                  subtypingCtx.enforceIsSubtypeExpAct(subFunRetType, expectedRetType, s"return type of method $funDescr that overrides $funDescr in $superT", subFunDeclPosOpt)(using fullTypeParamsCtx)
                  val precondOverrideIsValid = subFunPrecondOpt.forall(subFunPrecond => superFunPrecondOpt.exists(superFunPrecond => solver.canProveImplication(superFunPrecond.substitute(valsSubst), subFunPrecond)))
                  if (!precondOverrideIsValid) {
                    er.reportError(s"$funDescr in $subT overrides $funDescr in $superT but I cannot prove that the precondition of the overridden method is respected", subFunDeclPosOpt)
                  }
                }
                if (!subFunVisibility.atLeastAsPermissiveAs(superFunVisibility)) {
                  er.reportError(s"$funDescr in $subT overrides $funDescr in $superT but has a more restricted visibility", subFunDeclPosOpt)
                }
                if (!subFunPurity.conformsTo(superFunPurity)) {
                  er.reportError(s"$funDescr in $subT overrides $funDescr in $superT but violates its declared purity", subFunDeclPosOpt)
                }
            }
          }
        case _ => ()
      }
    }
  }

}
