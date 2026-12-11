package compiler.pipeline

import compiler.backend.Backend
import compiler.display.IRcornePrinter
import compiler.io.{SourceCodeProvider, StringWriter}
import compiler.ircornegen.{ClosuresNamer, IRcorneGenerator, ImportsScanner}
import compiler.irs.asts.Asts
import compiler.lexer.Lexer
import compiler.parser.Parser
import compiler.program.Program
import compiler.reasoning.Solver.TimeoutConfig
import compiler.reasoning.{BvInt32Mode, CounterexampleBox, IntHandlingMode}
import compiler.reporting.Errors.{ErrorReporter, ExitCode}
import compiler.runners.{CompilerExitSignal, StatsCollector}
import compiler.typing.contexts.TypeVariablesContext
import compiler.typing.phases.*
import compiler.typing.{HeapVarsTypeStore, OverridesStore, SubtypingInfo, TypeCandidatesStore}
import compiler.valproxies.ProxyStore

import java.nio.file.{Files, Path, StandardCopyOption}

/**
 * Contains methods producing pipelines for different tasks, indicated by their name
 */
object TasksPipelines {

  private val irIndentUnit = "  "
  private val irPrintTypes = true

  def compiler(
                outputDirectoryPath: Path,
                stdLibRootPath: Path,
                irDirectoryPathOpt: Option[Path],
                ihm: IntHandlingMode[?],
                timeoutConfig: TimeoutConfig,
                counterExBoxOpt: Option[CounterexampleBox],
                srcRootForPkgMismatchCheckOpt: Option[Path],
                timingMode: PhaseTimingMode,
                statsCollectorOpt: Option[StatsCollector],
                er: ErrorReporter = defaultErrorReporter
              ): CompilerStep[List[SourceCodeProvider], List[String]] = {
    given PhaseTimingMode = timingMode

    val closuresNamer = new ClosuresNamer
    val overridesStore = new OverridesStore
    typeCheckerImpl(ihm, timeoutConfig, er, statsCollectorOpt, counterExBoxOpt, closuresNamer, overridesStore, irDirectoryPathOpt, stdLibRootPath, srcRootForPkgMismatchCheckOpt)
      .andThen(Backend(outputDirectoryPath, disableOverflowChecks = ihm.isInstanceOf[BvInt32Mode.type], closuresNamer, overridesStore, er).maybeTimed("bytecode generation"))
      .andThen(CopyAdditionalClasses(outputDirectoryPath, stdLibRootPath).maybeTimed("classes insertion"))
  }

  def typeChecker(
                   irDirectoryPathOpt: Option[Path],
                   ihm: IntHandlingMode[?],
                   timeoutConfig: TimeoutConfig,
                   counterExBoxOpt: Option[CounterexampleBox],
                   stdLibRootPath: Path,
                   srcRootForPkgMismatchCheckOpt: Option[Path],
                   timingMode: PhaseTimingMode,
                   statsCollectorOpt: Option[StatsCollector],
                   er: ErrorReporter = defaultErrorReporter,
                   okReporter: String => Unit = println
                 ): CompilerStep[List[SourceCodeProvider], Unit] = {
    typeCheckerImpl(ihm, timeoutConfig, er, statsCollectorOpt, counterExBoxOpt, new ClosuresNamer, new OverridesStore, irDirectoryPathOpt, stdLibRootPath, srcRootForPkgMismatchCheckOpt)(using timingMode)
      .andThen(_ => ())
  }

  def multiFrontEnd(er: ErrorReporter, statsCollectorOpt: Option[StatsCollector]): CompilerStep[List[SourceCodeProvider], List[Asts.Source]] =
    MultiStep(Lexer(er))
      .andThen(DisplayAndTerminateIfErrors(er))
      .andThen(MultiStep(Parser(er, statsCollectorOpt)))
      .andThen(DisplayAndTerminateIfErrors(er))

  private def typeCheckerImpl(
                               ihm: IntHandlingMode[?],
                               timeoutConfig: TimeoutConfig,
                               er: ErrorReporter,
                               statsCollectorOpt: Option[StatsCollector],
                               counterExBoxOpt: Option[CounterexampleBox],
                               closuresNamer: ClosuresNamer,
                               overridesStore: OverridesStore,
                               irDirPathOpt: Option[Path],
                               stdLibRootPath: Path,
                               srcRootForPkgMismatchCheckOpt: Option[Path]
                             )(using PhaseTimingMode): CompilerStep[List[SourceCodeProvider], (Program, SubtypingInfo)] = {
    val typeVarsCtx = TypeVariablesContext()
    val proxyStore = ProxyStore()
    val typeCandidatesStore = TypeCandidatesStore()
    val heapVarsTypeStore = HeapVarsTypeStore()
    multiFrontEnd(er, statsCollectorOpt).maybeTimed("frontend")
      .andThen(ImportsScanner().maybeTimed("imports scanning"))
      .andThen(IRcorneGenerator(typeVarsCtx, proxyStore, typeCandidatesStore, closuresNamer, er, statsCollectorOpt, stdLibRootPath, srcRootForPkgMismatchCheckOpt).maybeTimed("ircorne generation"))
      .andThen(MaybePrintIRcorne("ir1-after-ir-gen.ircorne", proxyStore, typeCandidatesStore, identity, er, irDirPathOpt))
      .andThen(SubtypingChecker(proxyStore, er).maybeTimed("subtyping analysis"))
      .andThen(MaybePrintIRcorne("ir2-after-subtyping-check.ircorne", proxyStore, typeCandidatesStore, (program, subtypingInfo) => program, er, irDirPathOpt))
      .andThen(TypeAliasesAnalyzer(ihm, timeoutConfig, typeVarsCtx, proxyStore, typeCandidatesStore, heapVarsTypeStore, er, statsCollectorOpt, counterExBoxOpt).maybeTimed("type aliases analysis"))
      .andThen(MaybePrintIRcorne("ir3-after-typealiases-analysis.ircorne", proxyStore, typeCandidatesStore, (program, subtypingInfo) => program, er, irDirPathOpt))
      .andThen(DeclarationsChecker(ihm, timeoutConfig, typeVarsCtx, proxyStore, typeCandidatesStore, heapVarsTypeStore, er, statsCollectorOpt, counterExBoxOpt).maybeTimed("declarations analysis"))
      .andThen(MaybePrintIRcorne("ir4-after-decl-check.ircorne", proxyStore, typeCandidatesStore, (program, subtypingInfo) => program, er, irDirPathOpt))
      .andThen(TypeCandidatesInferrer(ihm, timeoutConfig, proxyStore, typeCandidatesStore, typeVarsCtx, counterExBoxOpt, er, statsCollectorOpt).maybeTimed("type candidates inference"))
      .andThen(MaybePrintIRcorne("ir5-after-candidates-inference.ircorne", proxyStore, typeCandidatesStore, (program, subtypingInfo) => program, er, irDirPathOpt))
      .andThen(TypeChecker(ihm, timeoutConfig, typeVarsCtx, proxyStore, typeCandidatesStore, heapVarsTypeStore, er, statsCollectorOpt, counterExBoxOpt, handleErrors = _ => ()).maybeTimed("type checking"))
      .andThen(MaybePrintIRcorne("ir6-after-typecheck.ircorne", proxyStore, typeCandidatesStore, (program, subtypingInfo) => program, er, irDirPathOpt))
      .andThen(DisplayAndTerminateIfErrors(er))
      .andThen(OverridesChecker(ihm, timeoutConfig, proxyStore, overridesStore, er, statsCollectorOpt, counterExBoxOpt).maybeTimed("overrides analysis"))
      .andThen(MaybePrintIRcorne("ir7-after-overrides-check.ircorne", proxyStore, typeCandidatesStore, (program, subtypingInfo) => program, er, irDirPathOpt))
  }

  extension [In, Out](phase: CompilerStep[In, Out]) private def maybeTimed(phaseName: String)(using ptm: PhaseTimingMode): CompilerStep[In, Out] = ptm match {
    case PhaseTimingMode.DontTime => phase
    case PhaseTimingMode.Time(timeConsumer) => TimedPhase(phaseName, phase, timeConsumer)
  }

  private def defaultErrorReporter: ErrorReporter =
    new ErrorReporter(errorsConsumer = System.err.print, exit = defaultExit)

  private def defaultExit(exitCode: ExitCode): Nothing = {
    throw CompilerExitSignal(exitCode)
  }

  private final class CopyAdditionalClasses(outputDirectoryPath: Path, additionalClassesPath: Path) extends CompilerStep[List[String], List[String]] {
    override def apply(input: List[String]): List[String] = {
      Files.walk(additionalClassesPath)
        .filter(p => p.toFile.isFile && p.toString.endsWith(".class"))
        .forEach { srcPath =>
          val relPath = additionalClassesPath.relativize(srcPath)
          val dstPath = outputDirectoryPath.resolve(relPath)
          Files.copy(srcPath, dstPath, StandardCopyOption.REPLACE_EXISTING)
        }
      input
    }
  }

  private final class TimedPhase[In, Out](phaseName: String, wrappedPhase: CompilerStep[In, Out], timeConsumer: (Long, String) => Unit) extends CompilerStep[In, Out] {
    override def apply(input: In): Out = {
      val startTime = System.currentTimeMillis()
      val result = wrappedPhase.apply(input)
      val endTime = System.currentTimeMillis()
      timeConsumer(endTime - startTime, phaseName)
      result
    }
  }

  private final class MaybePrintIRcorne[T](
                                            irFileName: String,
                                            proxyStore: ProxyStore,
                                            typeCandidatesStore: TypeCandidatesStore,
                                            extractProgram: T => Program,
                                            er: ErrorReporter,
                                            irDirPathOpt: Option[Path]
                                          ) extends CompilerStep[T, T] {
    override def apply(input: T): T = {
      irDirPathOpt.foreach { irDirPath =>
        IRcornePrinter(proxyStore, typeCandidatesStore, irIndentUnit, irPrintTypes)
          .andThen(StringWriter(irDirPath, irFileName, er, overwriteFileCallback = _ => true))
          .apply(extractProgram(input))
      }
      input
    }
  }

  private final class DisplayAndTerminateIfErrors[T](er: ErrorReporter) extends CompilerStep[T, T] {
    override def apply(input: T): T = {
      er.displayAndTerminateIfErrors()
      input
    }
  }

  enum PhaseTimingMode {
    case DontTime extends PhaseTimingMode
    case Time(timeConsumer: (Long, String) => Unit) extends PhaseTimingMode
  }

}
