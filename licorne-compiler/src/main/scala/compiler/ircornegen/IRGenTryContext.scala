package compiler.ircornegen

import compiler.identifiers.FunOrVarId

final case class IRGenTryContext(trackedVars: List[FunOrVarId])

object IRGenTryContext {
  def empty: IRGenTryContext = IRGenTryContext(List.empty)
}
