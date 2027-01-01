package compiler.backend

import compiler.irs.ircorne.Formulas.{HeapVarIdValue, IdValue}
import compiler.irs.ircorne.IRcorne.Scope
import compiler.lang.Types.PrimitiveType.NothingType
import compiler.lang.Types.{NamedType, Type}
import compiler.stdlib.StdLib
import compiler.typing.contexts.DealiasingContext

object RuntimeTypes {

  def dealiasedTypeOf(idVal: IdValue, currScope: Scope)(using dealiasingCtx: DealiasingContext): Type =
    dealiasingCtx.dealiasType(rawTypeOf(idVal, currScope).getOrElse(NothingType))

  def rawTypeOf(idVal: IdValue, currScope: Scope): Option[Type] = idVal match {
    case idVal: HeapVarIdValue => Some(NamedType(StdLib.heapVarTypeId, List.empty, List.empty))
    case _ => currScope.typeOfNoSmartcast(idVal)
  }
  
}
