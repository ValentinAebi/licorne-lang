package compiler.typing

import compiler.identifiers.FunOrVarId
import compiler.irs.ircorne.Formulas.IdValue
import compiler.irs.ircorne.IRcorne.TryVarData
import compiler.lang.Types.Type

sealed trait TypingTryContext {
  def sendSnapshot(snapshot: Map[FunOrVarId, IdValue], getType: IdValue => Type): Unit
}

final case class InTryBody(variables: List[TryVarData]) extends TypingTryContext {
  override def sendSnapshot(snapshot: Map[FunOrVarId, IdValue], getType: IdValue => Type): Unit = {
    for {
      tvd <- variables
    } {
      val idVal = snapshot.apply(tvd.varId)
      tvd.addReaching(idVal, getType(idVal))
    }
  }
}

case object NotInTryBody extends TypingTryContext {
  override def sendSnapshot(snapshot: Map[FunOrVarId, IdValue], getType: IdValue => Type): Unit = ()
}

enum HandlerContext {
  case InHandler(expectedResumeType: Type)
  case NotInHandler
}
