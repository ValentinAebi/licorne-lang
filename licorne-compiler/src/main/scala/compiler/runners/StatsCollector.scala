package compiler.runners

import scala.collection.mutable
import compiler.irs.asts.Asts.Source
import compiler.irs.ircorne.IRcorne.Instr
import compiler.reporting.Position
import compiler.runners.StatsCollector.ProgramPart

final class StatsCollector {

  private val programStats = ProgramPart("program")
  private val stdLibStats = ProgramPart("standard library")
  private val unpositionedStats = ProgramPart("unpositioned")

  private var smtAssertionsCnt = 0
  private var smtQueriesCnt = 0

  def scanSource(src: Source): Unit = {
    val alreadySeenLines = mutable.Set.empty[Int]
    src.preorderWalk { astNode =>
      dispatchProgramPart(astNode.getPosition) { pp =>
        pp.astNodesCnt += 1
        astNode.getPosition.foreach { pos =>
          if (alreadySeenLines.add(pos.line)) {
            pp.linesCnt += 1
          }
        }
      }
    }
  }

  def scanIrcorne(ircorne: Instr): Unit = {
    ircorne.traversePreOrder { instr =>
      dispatchProgramPart(instr.getPosition) { pp =>
        pp.ircorneInstrCnt += 1
      }
    }
  }

  def incrementSmtAssertionsCnt(): Unit = {
    smtAssertionsCnt += 1
  }

  def incrementSmtQueriesCnt(): Unit = {
    smtQueriesCnt += 1
  }

  override def toString: String = {
    val header = "================ [STATISTICS] ================"
    header + "\n\n" +
      programStats + "\n\n" +
      stdLibStats + "\n\n" +
      unpositionedStats + "\n\n" +
      ProgramPart.sum("TOTAL", programStats, stdLibStats, unpositionedStats) + "\n\n" +
      s"Total SMT assertions: $smtAssertionsCnt\n" +
      s"Total SMT queries: $smtQueriesCnt\n\n" +
      "Notes:\n" +
      " -LOC counts are underestimates, as they are based on ASTs.\n" +
      " -Unpositioned AST nodes obviously have no line number, hence the 0 LOC in the corresponding entry.\n" +
      " -If the compiler stops before an IR is emitted, some the corresponding count(s) will be 0.\n" +
      "=" * header.length
  }

  private def dispatchProgramPart(posOpt: Option[Position])(action: ProgramPart => Unit): Unit = posOpt match {
    case Some(pos) if pos.isStdLib => action(stdLibStats)
    case Some(pos) => action(programStats)
    case _ => action(unpositionedStats)
  }

}

object StatsCollector {

  private class ProgramPart(descr: String) {
    var linesCnt = 0
    var astNodesCnt = 0
    var ircorneInstrCnt = 0

    override def toString: String = {
      val header = s"--------------- [$descr] ---------------"
      s" $header\n" +
        s"LOC: $linesCnt\n" +
        s"AST nodes: $astNodesCnt\n" +
        s"IRcorne instructions: $ircorneInstrCnt\n" +
        " " + "-" * header.length
    }
  }

  object ProgramPart {

    private[StatsCollector] def sum(descr: String, parts: ProgramPart*): ProgramPart = {
      val sum = ProgramPart(descr)
      for (part <- parts) {
        sum.linesCnt += part.linesCnt
        sum.astNodesCnt += part.astNodesCnt
        sum.ircorneInstrCnt += part.ircorneInstrCnt
      }
      sum
    }

  }

}
