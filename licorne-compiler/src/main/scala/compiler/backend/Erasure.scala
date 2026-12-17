package compiler.backend

import compiler.lang.Types.PrimitiveType.{AnyType, IntType}
import compiler.lang.Types.*
import compiler.stdlib.StdLib
import compiler.typing.contexts.{DealiasingContext, TypeParamsContext}

object Erasure {

  def getRuntimeType(tpe: Type)(using tpCtx: TypeParamsContext, dealiasingCtx: DealiasingContext): Type = dealiasingCtx.dealiasType(tpe.withTypeVarsExpanded).baseTypeAssumingNoAlias match {
    case tpe@NamedType(tid, _, _) if tpCtx.isTypeParam(tpe) =>
      tpCtx.resolve(tid).get.upperBoundOpt.getOrElse(NullableType(AnyType))
    case NamedType(StdLib.arrayTypeId, List(elemType), Nil) =>
      NamedType(StdLib.arrayTypeId, List(getRuntimeType(elemType.withTypeVarsExpanded)), List.empty)
    case NamedType(tid, tArgs, args) => NamedType(tid, tArgs.map(getRuntimeType), List.empty)
    case tv: TypeVariable => getRuntimeType(tv.upperBoundOpt.getOrElse(NullableType(AnyType)))
    case rng: IntRangeType => rng.baseType
    case RefinedType(baseType, predicate) => getRuntimeType(baseType)
    case NullableType(nullatedType) => NullableType(getRuntimeType(nullatedType))
    case UnionType(types) => UnionType(types.map(getRuntimeType))
    case IntersectionType(types) =>
      val runtimeTypes = types.map(getRuntimeType)
      runtimeTypes.find(compiledToPrimitiveAssumingNoAlias).getOrElse(runtimeTypes.head)
    case ternaryType: TernaryType => getRuntimeType(ternaryType.toUnion)
    case ClosureType(params, result, enforcedPure) => NamedType(StdLib.closureTypeId, List.empty, List.empty)
    case tpe: PrimitiveType => tpe
  }
  
  def compiledToPrimitive(tpe: Type)(using dealiasingCtx: DealiasingContext): Boolean =
    compiledToPrimitiveAssumingNoAlias(dealiasingCtx.dealiasType(tpe))

  private def compiledToPrimitiveAssumingNoAlias(tpe: Type): Boolean = tpe match {
    case _: PrimitiveType => true
    case StdLib.charType => true
    case _ => false
  }

}
