package compiler.program

import compiler.identifiers.{FunOrVarId, TypeIdentifier}
import compiler.irs.ircorne.Formulas.IdValue
import compiler.irs.ircorne.IRcorne
import compiler.irs.ircorne.IRcorne.RealInstr
import compiler.lang.*
import compiler.lang.Types.PrimitiveType
import compiler.pipeline.CompilationStep.IRcorneGeneration
import compiler.reporting.Errors.{Err, ErrorReporter}
import compiler.reporting.Position
import compiler.valproxies.ProxyStore
import compiler.valuesconversion.GlobalValuesContext

import scala.collection.immutable.SeqMap
import scala.collection.mutable

final case class Program(
                          globalValuesContext: GlobalValuesContext,
                          interfaces: SeqMap[TypeIdentifier, InterfaceSignature],
                          classes: SeqMap[TypeIdentifier, ClassSignature],
                          objects: SeqMap[TypeIdentifier, ObjectSignature],
                          sealedInterfaces: SeqMap[TypeIdentifier, SealedInterfaceSignature],
                          dataclasses: SeqMap[TypeIdentifier, DataclassSignature],
                          typeAliases: SeqMap[TypeIdentifier, TypeAliasSignature],
                          effects: SeqMap[TypeIdentifier, EffectSignature],
                          functions: SeqMap[(TypeIdentifier, FunctionDescriptor), IRcorne.Function],
                          fieldInitializers: Map[TypeIdentifier, Map[FunOrVarId, (Iterable[RealInstr], IdValue)]]
                        ) {

  val runtimeSignatures: Iterable[RuntimeTypeSignature] = (interfaces ++ classes ++ objects ++ sealedInterfaces ++ dataclasses).values

  val allTypeSignatures: Iterable[TypeSignature] = runtimeSignatures ++ typeAliases.values
  
  def allFunctions: Iterable[FunctionSignature] = runtimeSignatures.flatMap(_.functions.values)

}

object Program {

  final class Builder(er: ErrorReporter, proxyStore: ProxyStore) {
    private val signatures = mutable.LinkedHashMap.empty[TypeIdentifier, TypeSignature]
    private val effects = mutable.LinkedHashMap.empty[TypeIdentifier, EffectSignature]
    
    def currentSignaturesView: collection.Map[TypeIdentifier, TypeSignature] = signatures

    val globalValuesContext: GlobalValuesContext = GlobalValuesContext(proxyStore)

    def saveSignature(sig: TypeSignature): Unit = {
      if (PrimitiveType.values.exists(_.str == sig.id.toString)) {
        er.report(Err(IRcorneGeneration, s"identifier ${sig.id} is illegal since it conflicts with a primitive type", sig.declPosOpt))
      } else if (signatures.contains(sig.id)) {
        er.report(Err(IRcorneGeneration, s"redefinition of type ${sig.id}", sig.declPosOpt))
      } else {
        signatures(sig.id) = sig
      }
    }
    
    def saveEffect(sig: EffectSignature): Unit = {
      if (effects.contains(sig.effectName)) {
        er.report(Err(IRcorneGeneration, s"redefinition of effect ${sig.effectName}", sig.declPosOpt))
      } else {
        effects(sig.effectName) = sig
      }
    }

    def build(
               allFunctions: SeqMap[(TypeIdentifier, FunctionDescriptor), IRcorne.Function],
               allFieldInitializers: Map[TypeIdentifier, Map[FunOrVarId, (Iterable[RealInstr], IdValue)]]
             ): Program = {
      val interfacesB = SeqMap.newBuilder[TypeIdentifier, InterfaceSignature]
      val classesB = SeqMap.newBuilder[TypeIdentifier, ClassSignature]
      val packagesB = SeqMap.newBuilder[TypeIdentifier, ObjectSignature]
      val sealedInterfaces = SeqMap.newBuilder[TypeIdentifier, SealedInterfaceSignature]
      val dataclasses = SeqMap.newBuilder[TypeIdentifier, DataclassSignature]
      val typeAliasesB = SeqMap.newBuilder[TypeIdentifier, TypeAliasSignature]
      for ((id, sig) <- signatures) {
        sig match {
          case sig: InterfaceSignature => interfacesB.addOne(id, sig)
          case sig: ClassSignature => classesB.addOne(id, sig)
          case sig: ObjectSignature => packagesB.addOne(id, sig)
          case sig: SealedInterfaceSignature => sealedInterfaces.addOne(id, sig)
          case sig: DataclassSignature => dataclasses.addOne(id, sig)
          case sig: TypeAliasSignature => typeAliasesB.addOne(id, sig)
        }
      }
      Program(
        globalValuesContext,
        interfacesB.result(),
        classesB.result(),
        packagesB.result(),
        sealedInterfaces.result(),
        dataclasses.result(),
        typeAliasesB.result(),
        SeqMap.from(effects),
        allFunctions,
        allFieldInitializers
      )
    }
  }

}
