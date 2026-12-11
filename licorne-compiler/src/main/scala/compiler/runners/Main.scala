package compiler.runners

import compiler.gennames.FileExtensions.dot
import compiler.io.{SourceCodeProvider, SourceFile}
import compiler.pipeline.TasksPipelines
import compiler.pipeline.TasksPipelines.PhaseTimingMode
import compiler.reasoning.Solver.TimeoutConfig
import compiler.reasoning.{ArithIntMode, BvInt32Mode, CounterexampleBox, IntHandlingMode}
import compiler.reporting.Errors.cmdLineExitCode
import compiler.setup.EnvironmentVariables

import java.nio.file.{Files, InvalidPathException, Path, Paths}
import scala.annotation.tailrec
import scala.collection.mutable

object Main {

  private val defaultSrcDir = "./src"
  private val defaultClassOutDir = "./classes"

  private type MutArgsMap = mutable.Map[String, Option[String]]

  def main(args: Array[String]): Unit = try {
    val cmdLine = args.mkString(" ")
    try {
      val (action, pathStrs) = parseCmdLine(splitAtSpacesExceptBetweenBrackets(cmdLine))
      val paths = extractAllPaths(pathStrs)
      val sourceFiles = paths.map(p => SourceFile(p.toString))
      action.run(sourceFiles)
    } catch {
      case e: InvalidPathException => error(e.getMessage)
    }
  } catch {
    case CompilerExitSignal(exitCode) =>
      System.exit(exitCode)
  }

  private def extractAllPaths(pathStrs: List[String]): List[Path] = {
    pathStrs.flatMap { ps =>
      val path = Path.of(ps)
      val file = path.toFile
      if (!file.exists()) {
        error(s"file not found: $path")
      }
      if file.isFile then List(path)
      else Files.walk(path).toArray(new Array[Path](_))
    }.filter(_.toString.endsWith(dot(_.licorne)))
  }

  private def splitAtSpacesExceptBetweenBrackets(cmdLine: String): List[String] = {

    val charsAndDepths = cmdLine.foldLeft(List((0.toChar, 0))) { (reversedCharsAndDepths, currChar) =>
      val currDepth = reversedCharsAndDepths.head._2
      currChar match {
        case '[' if currDepth > 0 => error("nested lists are not supported")
        case '[' => (currChar, currDepth + 1) :: reversedCharsAndDepths
        case ']' if currDepth == 0 => error("unexpected ']'")
        case ']' => (currChar, currDepth - 1) :: reversedCharsAndDepths
        case _ => (currChar, currDepth) :: reversedCharsAndDepths
      }
    }.reverse.tail

    @tailrec def split(wordsReversed: List[String], currWordReversed: List[Char], charsAndDepth: List[(Char, Int)]): List[String] = {
      charsAndDepth match {
        case Nil =>
          (currWordReversed.reverse.mkString :: wordsReversed).reverse
        case (currChar, 0) :: tail if currChar.isWhitespace =>
          split(currWordReversed.reverse.mkString :: wordsReversed, Nil, tail)
        case (currChar, _) :: tail =>
          split(wordsReversed, currChar :: currWordReversed, tail)
      }
    }

    split(Nil, Nil, charsAndDepths)
  }

  private def parseCmdLine(cmdLine: List[String]): (Action, List[String]) = {
    cmdLine match {
      case Nil => error("empty command")
      case cmd :: tail => {
        if (cmd == "help") {
          displayHelp()
          println(EnvironmentVariables.envGetLicorneHome(displayErrorIfNotSet = false) match {
            case Some(licHome) => s"${EnvironmentVariables.licorneHome} is set and points to $licHome"
            case None => s"${EnvironmentVariables.licorneHome} is not set"
          })
          throw CompilerExitSignal(cmdLineExitCode)
        }
        val (args, filesRaw) = tail.span(_.startsWith("-"))
        val files = if filesRaw.isEmpty && Files.exists(currentWorkingDir().resolve(defaultSrcDir)) then List(defaultSrcDir) else filesRaw
        if (files.isEmpty) {
          error(s"no input files and no $defaultSrcDir found")
        }
        val argsMap = parseArgs(Nil, args.map(_.substring(1)))
        cmd match {
          case "run" => (Run(argsMap), files)
          case "compile" => (Compile(argsMap), files)
          case "typecheck" => (TypeCheck(argsMap), files)
          case _ => error(s"unknown command: $cmd")
        }
      }
    }
  }

  /**
   * Parse the arguments of a command
   *
   * @param alrParsed already parsed
   * @param rem       remaining words to parse
   * @return a map arg -> value
   */
  @tailrec private def parseArgs(alrParsed: List[(String, Option[String])], rem: List[String]): MutArgsMap = {
    rem match {
      case Nil => mutable.Map.from(alrParsed)
      case head :: tail =>
        head.split("=", 2).toList match {
          case noValArg :: Nil => parseArgs((noValArg, None) :: alrParsed, tail)
          case arg :: value :: Nil => parseArgs((arg, Some(value)) :: alrParsed, tail)
          case _ => assert(false)
        }
    }
  }

  private def getValuedArg(argName: String, argsMap: MutArgsMap, optDefault: => Option[String] = None): String = {
    argsMap.remove(argName).getOrElse(optDefault).getOrElse(error(s"missing required argument: $argName"))
  }

  private def getValuedArgOpt(argName: String, argsMap: MutArgsMap): Option[String] = {
    argsMap.remove(argName).map {
      case Some(value) => value
      case None => error(s"missing value for argument $argName")
    }
  }

  private def getUnvalArg(argName: String, argsMap: MutArgsMap): Boolean = {
    argsMap.remove(argName) match {
      case None => false
      case Some(None) => true
      case Some(_) => error(s"argument $argName takes no value")
    }
  }

  private def getOutputNameArg(sources: List[SourceCodeProvider], argsMap: MutArgsMap, defaultOutputName: String): String = {
    getValuedArg("out-file", argsMap, Some(defaultOutputName))
  }

  private def getOutDirArg(argsMap: MutArgsMap): Path = {
    Paths.get(getValuedArg("out-dir", argsMap, Some(defaultClassOutDir)))
  }

  private def getLicorneStdLibRootDirArg(argsMap: MutArgsMap): Path = {
    Paths.get(getValuedArg("licorne-root", argsMap, EnvironmentVariables.envGetLicorneHome(displayErrorIfNotSet = true)), "licorne-stdlib")
  }

  private def getIRDirArg(argsMap: MutArgsMap): Option[Path] = {
    getValuedArgOpt("ir-dir", argsMap).map(Paths.get(_))
  }

  private def getIntHandlingModeArg(argsMap: MutArgsMap): IntHandlingMode[?] = {
    val smtIntArith = "arith"
    val smtIntBitvec = "bitvec"
    getValuedArg("smt-int", argsMap, Some(smtIntArith)) match {
      case `smtIntArith` => ArithIntMode
      case `smtIntBitvec` => BvInt32Mode
      case unknown => error("unknown SMT integer mode: " + unknown)
    }
  }

  private def getTimeoutConfigArgs(argsMap: MutArgsMap): TimeoutConfig = {
    getValuedArg("timeout", argsMap, Some("2")).toIntOption match {
      case None =>
        error("invalid timeout value: not parsable as an integer")
      case Some(timeoutSeconds) =>
        getValuedArg("timeouts-count", argsMap, Some("10")).toIntOption match {
          case None =>
            error("timeouts count is not a valid number")
          case Some(timeoutsCnt) => TimeoutConfig(timeoutSeconds, timeoutsCnt)
        }
    }
  }

  private def getPkgCheckDir(argsMap: MutArgsMap): Option[Path] = {
    val arg = getValuedArg("project-src-root", argsMap, Some(defaultSrcDir))
    Option.when(arg != "NONE")(Paths.get(arg))
  }

  private def getTimingModeArg(argsMap: MutArgsMap): PhaseTimingMode =
    if getUnvalArg("timing", argsMap)
    then PhaseTimingMode.Time((time, phaseName) => println(s"$phaseName: $time ms"))
    else PhaseTimingMode.DontTime

  private def getCounterExBoxArg(argsMap: MutArgsMap): Option[CounterexampleBox] = {
    Option.when(getUnvalArg("counter-ex", argsMap))(new CounterexampleBox)
  }

  private def getProgramArgsArg(argsMap: MutArgsMap): Array[String] = {
    val emptyArrStr = "[]"
    val arrayStr = getValuedArg("args", argsMap, Some(emptyArrStr))
    if (!(arrayStr.startsWith("[") && arrayStr.endsWith("]"))) {
      error("program arguments must be given as a list (surrounded by brackets and separated by whitespaces)")
    }
    if arrayStr == emptyArrStr then Array.empty else arrayStr.tail.init.split(' ')
  }

  private def getStatsCollectorOpt(argsMap: MutArgsMap): Option[StatsCollector] =
    Option.when(getUnvalArg("stats", argsMap))(new StatsCollector)

  private def currentWorkingDir(): Path = Paths.get("").toAbsolutePath

  // Actions, i.e. description of commands to the cmdline program -----------------------------------------------

  private trait Action {
    def run(sources: List[SourceCodeProvider]): Unit
  }

  /**
   * Run command (compile and run)
   */
  private case class Run(argsMap: MutArgsMap) extends Action {
    override def run(sources: List[SourceCodeProvider]): Unit = {
      val outDirPath = getOutDirArg(argsMap)
      val isDir = getIRDirArg(argsMap)
      val ihm = getIntHandlingModeArg(argsMap)
      val timeoutConfig = getTimeoutConfigArgs(argsMap)
      val counterExBoxOpt = getCounterExBoxArg(argsMap)
      val stdLibRoot = getLicorneStdLibRootDirArg(argsMap)
      val stdLibSources = collectStdLib(stdLibRoot)
      val pkgCheckRootDir = getPkgCheckDir(argsMap)
      val timingMode = getTimingModeArg(argsMap)
      val statsCollectorOpt = getStatsCollectorOpt(argsMap)
      val compiler = TasksPipelines.compiler(outDirPath, stdLibRoot, isDir, ihm, timeoutConfig, counterExBoxOpt, pkgCheckRootDir, timingMode, statsCollectorOpt)
      val programArgs = getProgramArgsArg(argsMap)
      reportUnknownArgsIfAny(argsMap)
      val mainClasses = try {
        compiler.apply(sources ++ stdLibSources)
      } finally {
        statsCollectorOpt.foreach(println)
      }
      if (mainClasses.isEmpty) {
        error("no main class found")
      } else if (mainClasses.size >= 2) {
        error("found more than one main class")
      }
      val process = new Runner(error, outDirPath).runMain(mainClasses.head, inheritIO = true, programArgs)
      val exitCode = process.waitFor()
      if (exitCode != 0) {
        System.err.println(s"Process terminated with error code $exitCode")
      }
    }
  }

  /**
   * Compile command
   */
  private case class Compile(argsMap: MutArgsMap) extends Action {
    override def run(sources: List[SourceCodeProvider]): Unit = {
      val outDirPath = getOutDirArg(argsMap)
      val irDir = getIRDirArg(argsMap)
      val ihm = getIntHandlingModeArg(argsMap)
      val timeoutConfig = getTimeoutConfigArgs(argsMap)
      val counterExBoxOpt = getCounterExBoxArg(argsMap)
      val stdLibRoot = getLicorneStdLibRootDirArg(argsMap)
      val stdLibSources = collectStdLib(stdLibRoot)
      val pkgCheckRootDir = getPkgCheckDir(argsMap)
      val timingMode = getTimingModeArg(argsMap)
      val statsCollectorOpt = getStatsCollectorOpt(argsMap)
      val compiler = TasksPipelines.compiler(outDirPath, stdLibRoot, irDir, ihm, timeoutConfig, counterExBoxOpt, pkgCheckRootDir, timingMode, statsCollectorOpt)
      reportUnknownArgsIfAny(argsMap)
      try {
        compiler.apply(sources ++ stdLibSources)
      } finally {
        statsCollectorOpt.foreach(println)
      }
    }
  }

  /**
   * Typecheck command (typecheck a file)
   */
  private case class TypeCheck(argsMap: MutArgsMap) extends Action {
    override def run(sources: List[SourceCodeProvider]): Unit = {
      val irDir = getIRDirArg(argsMap)
      val ihm = getIntHandlingModeArg(argsMap)
      val timeoutConfig = getTimeoutConfigArgs(argsMap)
      val counterExBoxOpt = getCounterExBoxArg(argsMap)
      val stdLibRoot = getLicorneStdLibRootDirArg(argsMap)
      val stdLibSources = collectStdLib(stdLibRoot)
      val pkgCheckRootDir = getPkgCheckDir(argsMap)
      val timingMode = getTimingModeArg(argsMap)
      val statsCollectorOpt = getStatsCollectorOpt(argsMap)
      val typeChecker = TasksPipelines.typeChecker(irDir, ihm, timeoutConfig, counterExBoxOpt, stdLibRoot, pkgCheckRootDir, timingMode, statsCollectorOpt)
      reportUnknownArgsIfAny(argsMap)
      try {
        typeChecker.apply(sources ++ stdLibSources)
      } finally {
        statsCollectorOpt.foreach(println)
      }
      println("typecheck: done")
    }
  }

  private def collectStdLib(stdLibRoot: Path): List[SourceCodeProvider] = {
    Files.walk(stdLibRoot)
      .map(_.toAbsolutePath.toString)
      .filter(_.endsWith(dot(_.licorne)))
      .map(SourceFile(_, isStdLib = true))
      .toArray(new Array[SourceCodeProvider](_))
      .toList
  }

  private def error(msg: String): Nothing = {
    System.err.println(msg)
    throw CompilerExitSignal(cmdLineExitCode)
  }

  private def reportUnknownArgsIfAny(argsMap: MutArgsMap): Unit = {
    if (argsMap.nonEmpty) {
      error(s"unknown argument(s): ${argsMap.keys.mkString(", ")}")
    }
  }

  private def displayHelp(): Unit = {
    println(
      s"""
         |Command: <cmd> [<arg>*] <file>*
         |   e.g. run -out-dir=output examples/sorting.lic
         |   If no file is specified, it will look for the $defaultSrcDir folder and compile its content.
         |
         |run: compile and run the program
         | args: -out-dir=...: optional, directory where to write the compiled class files (default is $defaultClassOutDir)
         |       -ir-dir=...: optional, directory where to write the IR representation of the program (not written by default)
         |       -smt-int=arith|bitvec: optional, integer handling mode by the SMT solver (default is arith)
         |       -timeout: SMT solver timeout, in seconds (default is 2)
         |       -timeouts-count: number of tolerated SMT timeouts before aborting (default is 10)
         |       -counter-ex: displays the counter-examples found by the SMT solver
         |       -licorne-root: optional, root directory for Licorne standard library (default is ${EnvironmentVariables.licorneHome})
         |       -args=[...]: optional, arguments to be passed to the executed program (e.g. -args=[foo bar baz])
         |       -project-src-root=...|NONE: optional, source root directory for package name checks (default is $defaultSrcDir, NONE means no package name checks)
         |       -timing: time compiler phases
         |       -stats: displays some statistics about the compiled program (LOC, IR nodes, SMT queries)
         |compile: compile the program
         | args: -out-dir=...: optional, directory where to write the compiled class files (default is $defaultClassOutDir)
         |       -ir-dir=...: optional, directory where to write the IR representation of the program (not written by default)
         |       -smt-int=arith|bitvec: optional, integer handling mode by the SMT solver (default is arith)
         |       -timeout: SMT solver timeout, in seconds (default is 2)
         |       -timeouts-count: number of tolerated SMT timeouts before aborting (default is 10)
         |       -counter-ex: displays the counter-examples found by the SMT solver
         |       -licorne-root: optional, root directory for Licorne standard library (default is ${EnvironmentVariables.licorneHome})
         |       -project-src-root=...|NONE: optional, source root directory for package name checks (default is $defaultSrcDir, NONE means no package name checks)
         |       -timing: time compiler phases
         |       -stats: displays some statistics about the compiled program (LOC, IR nodes, SMT queries)
         |typecheck: parse and typecheck the program
         | args: -ir-dir=...: optional, directory where to write the IR representation of the program (not written by default)
         |       -smt-int=arith|bitvec: optional, integer handling mode by the SMT solver (default is arith)
         |       -counter-ex: displays the counter-examples found by the SMT solver
         |       -licorne-root: optional, root directory for Licorne standard library (default is ${EnvironmentVariables.licorneHome})
         |       -project-src-root=...|NONE: optional, source root directory for package name checks (default is $defaultSrcDir, NONE means no package name checks)
         |       -timing: time compiler phases
         |       -stats: displays some statistics about the compiled program (LOC, IR nodes, SMT queries)
         |help: displays help (this)
         |""".stripMargin)
  }

  extension (str: String) private def withHeadUppercase: String = {
    if str.isEmpty then str
    else str.head.toUpper +: str.tail
  }

  @tailrec private def yesNoQuestion(prompt: String): Boolean = {
    println(prompt)
    val input = scala.io.StdIn.readLine()
    val lowerCaseInput = input.toLowerCase
    if (Set("y", "yes").contains(lowerCaseInput)) {
      true
    } else if (Set("n", "no").contains(lowerCaseInput)) {
      false
    } else {
      println("expected 'yes' or 'no'")
      yesNoQuestion(prompt)
    }
  }

}
