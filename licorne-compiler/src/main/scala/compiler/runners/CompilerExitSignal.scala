package compiler.runners

final case class CompilerExitSignal(exitCode: Int) extends Throwable
