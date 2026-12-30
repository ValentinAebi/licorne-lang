package compiler.parser

import compiler.identifiers.{ItId, NormalFunOrVarId, TypeIdentifier}
import compiler.irs.asts.Asts.*
import compiler.irs.tokens.Tokens.*
import compiler.parser.primitives.ParseTree.^:
import compiler.parser.primitives.TreeParsers.*
import compiler.pipeline.CompilationStep.Parsing
import compiler.pipeline.{CompilationStep, CompilerStep}
import compiler.reporting.Errors.{Err, ErrorReporter}
import compiler.lang.{FuncVisibility, Keyword, Operator, Operators, Overridability, Purity, ReassigPermission, TypeVisibility, Types, Variance}
import compiler.lang.Operator.*
import compiler.lang.Keyword.*
import compiler.lang.Types.PrimitiveType
import compiler.parser.primitives.{BinaryOperatorsParser, ParsingIterator, ParsingMismatchSignal}
import compiler.runners.StatsCollector

import scala.compiletime.uninitialized
import scala.util.boundary

final class Parser(er: ErrorReporter, statsCollectorOpt: Option[StatsCollector]) extends CompilerStep[(List[PositionedToken], String), Source] {
  private implicit val implErrorReporter: ErrorReporter = er
  private var parsingIterator: ParsingIterator = uninitialized

  private given CompilationStep = Parsing

  private type P[X] = AnyTreeParser[X]

  // ---------- Syntax primitives -----------------------------------------------------------------------

  private def op(operators: Operator*) = treeParser(operators.toList.map(op => s"'${op.str}'")) {
    case OperatorToken(operator) if operators.contains(operator) => operator
  }

  private def kw(keywords: Keyword*) = treeParser(keywords.toList.map(kw => s"'${kw.str}'")) {
    case KeywordToken(keyword) if keywords.contains(keyword) => keyword
  }

  private def kwPos(keywords: Keyword*) = treeParserPositioned(keywords.toList.map(kw => s"'${kw.str}'")) {
    case KeywordToken(keyword) if keywords.contains(keyword) => keyword
  }

  private val lowName = treeParser(List("an identifier starting with a lowercase")) {
    case FirstLowercaseIdentifierToken(strValue) => strValue
  }

  private val highName = treeParser(List("an identifier starting with an uppercase")) {
    case FirstUppercaseIdentifierToken(strValue) => strValue
  }

  private val nonNegativeNumericLiteralValue: FinalTreeParser[NumericLiteral] = treeParser(List(s"a numeric literal")) {
    case IntLitToken(value) => IntLit(value)
    case DoubleLitToken(value) => DoubleLit(value)
  }

  private val nonNumericLiteralValue: FinalTreeParser[NonNumericLiteral] = treeParser(List(s"a non numeric literal")) {
    case UnitLitToken => UnitLit()
    case BoolLitToken(value) => BoolLit(value)
    case CharLitToken(value) => CharLit(value)
    case StringLitToken(value) => StringLit(value)
  }

  private val nullRef = kw(Null) map {
    _ => NullRef()
  }

  private val endl = treeParser(List("the end of the line")) {
    case EndlToken => ()
  }

  private val endOfFile = treeParser(List("the end of the file")) {
    case EndOfFileToken => ()
  }

  private val assig = op(Assig).ignored
  private val openParenth = op(OpeningParenthesis).ignored
  private val closeParenth = op(ClosingParenthesis).ignored
  private val openBrace = op(OpeningBrace).ignored
  private val closeBrace = op(ClosingBrace).ignored
  private val openBracket = op(OpeningBracket).ignored
  private val closeBracket = op(ClosingBracket).ignored
  private val comma = op(Comma).ignored
  private val dot = op(Dot).ignored
  private val dotDot = op(DotDot).ignored
  private val sharp = op(Sharp).ignored
  private val colon = op(Colon).ignored
  private val statementSep = withDescription("a statement separator")(op(Semicolon) OR endl).ignored
  private val semicolon = op(Semicolon).ignored
  private val maybeSemicolon = opt(op(Semicolon)).ignored
  private val -> = op(RightArrow).ignored
  private val doubleExclMark = op(DoubleExclamationMark)
  private val verticalBar = op(VerticalBar).ignored
  private val ampersand = op(Ampersand).ignored
  private val arobase = op(Arobase).ignored

  private val unaryOperator = op(Minus, ExclamationMark)
  private val assignmentOperator = op(PlusEq, MinusEq, TimesEq, DivEq, ModuloEq, PlusPlusEq, Assig)

  // ---------- Syntax description -----------------------------------------------------------------------

  private lazy val funOrVarId = lowName map (NormalFunOrVarId(_))

  private lazy val typeIdentifier = withDescription("a type identifier") {
    highName OR (sharp ::: dot ::: repeatWithSepNonZero(lowName, dot) ::: dot ::: highName) map {
      case prefixes ^: actualId =>
        TypeIdentifier(prefixes, actualId)
      case actualId: String =>
        TypeIdentifier(Nil, actualId)
    }
  }

  private lazy val source: FinalTreeParser[Source] = {
    opt(pkgDecl.recover(topLevelRecoveryStrategy)).map(_.flatten) :::
      repeat((importStat ::: maybeSemicolon).recover(topLevelRecoveryStrategy)).map(_.flatten) :::
      repeat((topLevelDef ::: maybeSemicolon).recover(topLevelRecoveryStrategy)).map(_.flatten) :::
      endOfFile.ignored map {
      case pkgDeclOpt ^: imports ^: defs => Source(pkgDeclOpt, imports, defs)
    }
  }

  private lazy val pkgDecl = withDescription("a package declaration") {
    kw(Package).ignored ::: repeatWithSep(lowName, dot) ::: maybeSemicolon map {
      case nameParts => PackageDecl(nameParts)
    }
  }

  private lazy val funIdImport = funOrVarId ::: opt(kw(As).ignored ::: funOrVarId) map {
    case funId ^: aliasOpt => (funId, aliasOpt)
  }

  private lazy val importStat = withDescription("an import statement") {
    kw(Import).ignored ::: repeat(lowName ::: dot) ::: highName
      ::: opt(kw(As).ignored ::: highName OR dot ::: (funIdImport OR openBrace ::: repeatWithSep(funIdImport, comma) ::: closeBrace OR op(Times))) map {
      case prefix ^: importedName ^: None =>
        TypeImportStat(TypeIdentifier(prefix, importedName), None)
      case prefix ^: importedName ^: Some(alias: String) =>
        TypeImportStat(TypeIdentifier(prefix, importedName), Some(alias))
      case prefix ^: importedName ^: Some(singleImportedFun: (NormalFunOrVarId, Option[NormalFunOrVarId])) =>
        FunctionsImportStat(TypeIdentifier(prefix, importedName), Some(List(singleImportedFun)))
      case prefix ^: importedName ^: Some(importedFunctions: List[(NormalFunOrVarId, Option[NormalFunOrVarId])]) =>
        FunctionsImportStat(TypeIdentifier(prefix, importedName), Some(importedFunctions))
      case prefix ^: importedName ^: Some(_: Operator /* this has to be Times (wildcard import) */) =>
        FunctionsImportStat(TypeIdentifier(prefix, importedName), None)
    }
  }

  private lazy val topLevelDef: P[TopLevelDef] = withDescription("a top level definition") {
    typeVisibilityModifierOpt ::: (interfaceDef OR objectDef OR classDef OR sealedInterfaceDef OR dataClassDef OR typeAliasDef OR effectDef) map {
      case visibility ^: df =>
        df.visibility = visibility
        df
    }
  }

  private lazy val interfaceDef: P[InterfaceDef] = withDescription("an interface declaration") {
    kw(Interface).ignored ::: highName ::: typeParamsPossiblyWithVarianceListOpt ::: supertypesListOpt ::: methodsListOpt map {
      case id ^: typeParams ^: supertypes ^: functions =>
        InterfaceDef(id, typeParams, functions, supertypes, TypeVisibility.Public)
    }
  }

  private lazy val classDef: P[ClassDef] = withDescription("a class declaration") {
    kw(Class).ignored ::: highName ::: typeParamsPossiblyWithVarianceListOpt
      ::: opt(openParenth ::: repeatWithSep(classParamTreeWithOptDefault, comma) ::: closeParenth)
      ::: supertypesListOpt ::: fieldsAndMethodsListOpt map {
      case moduleName ^: typeParams ^: paramsOpt ^: supertypes ^: (encapsulatedFields, functions) =>
        ClassDef(moduleName, typeParams, paramsOpt.getOrElse(Nil), encapsulatedFields, functions, supertypes, TypeVisibility.Public)
    }
  }

  private lazy val objectDef: P[ObjectDef] = withDescription("an object declaration") {
    kw(Object).ignored ::: highName ::: supertypesListOpt ::: methodsListOpt map {
      case objectName ^: supertypes ^: functions =>
        ObjectDef(objectName, functions, supertypes, TypeVisibility.Public)
    }
  }

  private lazy val sealedInterfaceDef = withDescription("a sealed class declaration") {
    kw(Sealed).ignored ::: kw(Interface).ignored ::: highName ::: typeParamsPossiblyWithVarianceListOpt ::: supertypesListOpt ::: methodsListOpt map {
      case id ^: typeParams ^: supertypes ^: functions => SealedInterfaceDef(id, typeParams, functions, supertypes, TypeVisibility.Public)
    }
  }

  private lazy val dataClassDef = withDescription("a data class declaration") {
    kw(Data).ignored ::: kw(Class).ignored ::: highName ::: typeParamsPossiblyWithVarianceListOpt
      ::: opt(openParenth ::: repeatWithSep(dataclassParamWithOptDefault, comma) ::: closeParenth) ::: supertypesListOpt ::: methodsListOpt map {
      case name ^: typeParams ^: fieldsOpt ^: supertypes ^: functions =>
        DataClassDef(name, typeParams, fieldsOpt.getOrElse(Nil), functions, supertypes, TypeVisibility.Public)
    }
  }

  private lazy val typeAliasDef: P[TypeAliasDef] = withDescription("a typealias definition") {
    opt(kw(Opaque)) ::: kw(Typealias).ignored ::: highName ::: typeParamsPossiblyWithVarianceListOpt
      ::: opt(openParenth ::: repeatWithSep(simpleParamTree, comma) ::: closeParenth)
      ::: assig ::: typeTree map {
      case opaqueOpt ^: typeName ^: typeParams ^: paramsOpt ^: rhs => TypeAliasDef(typeName, typeParams, paramsOpt.getOrElse(List.empty), rhs, TypeVisibility.Public, isOpaque = opaqueOpt.isDefined)
    }
  }
  
  private lazy val effectDef: P[EffectDef] = withDescription("an effect definition") {
    kw(Effect).ignored ::: highName ::: typeParamsWithoutVarianceListOpt ::: opt(openParenth ::: repeatWithSep(simpleParamTree, comma) ::: closeParenth) ::: opt(`->` ::: typeTree) map {
      case effectName ^: tParamsList ^: argsParamsListOpt ^: resumeTypeOpt =>
        EffectDef(effectName, tParamsList, argsParamsListOpt.getOrElse(List.empty), resumeTypeOpt, TypeVisibility.Public)
    }
  }

  private lazy val encapsulatedFieldDef = withDescription("a field definition") {
    (kw(Val) OR kw(Var)) ::: funOrVarId ::: opt(colon ::: typeTree) ::: assig ::: concreteExpr map {
      case valOrVarKw ^: fieldId ^: typeOpt ^: rhs => EncapsulatedFieldDef(fieldId, typeOpt, rhs, isReassignable = valOrVarKw == Var)
    }
  }

  private lazy val typeVisibilityModifierOpt = {
    opt(kw(Private).ignored ::: opt(openParenth ::: repeatWithSep(lowName, dot) ::: closeParenth)) map {
      case Some(Some(pkgParts)) => TypeVisibility.PkgPrivate(pkgParts)
      case Some(None) => TypeVisibility.FilePrivate
      case None => TypeVisibility.Public
    }
  }

  private lazy val funDef = withDescription("a function declaration") {

    def isUnitType(typeTree: TypeTree): Boolean = typeTree match {
      case PrimitiveTypeTree(PrimitiveType.UnitType) => true
      case _ => false
    }

    opt(kw(Private, Open)) ::: opt(kw(Pure)) ::: kw(Fun).ignored ::: funOrVarId ::: typeParamsWithoutVarianceListOpt
      ::: openParenth ::: repeatWithSep(funParamTree, comma) ::: opt(kw(Where).ignored ::: concreteExpr) ::: closeParenth
      ::: opt(colon ::: typeTree) ::: opt(functionBody) map {
      case optModif ^: optPure ^: funName ^: typeParams ^: params ^: optPrecond ^: optRetType ^: bodyWithMetadataOpt =>
        if (bodyWithMetadataOpt.exists(_.isSingleExprBody) && optRetType.forall(isUnitType)) {
          er.report(Err(Parsing, s"single-expression methods are not allowed to return ${PrimitiveType.UnitType}", bodyWithMetadataOpt.get.body.getPosition))
        }
        val overridability = optModif match {
          case Some(Open) => Overridability.Open
          case _ if bodyWithMetadataOpt.isDefined => Overridability.Final
          case _ => Overridability.Abstract
        }
        FunDef(funName, typeParams, params, optRetType, optPrecond, bodyWithMetadataOpt.map(_.body),
          visibility = if optModif.contains(Keyword.Private) then FuncVisibility.Private else FuncVisibility.Public,
          overridability,
          purity = if optPure.isDefined then Purity.Pure else Purity.PossiblyImpure,
          bodyWithMetadataOpt.map(_.isPublicBody).exists(identity)
        )
    }
  }

  private lazy val functionBody: P[(body: Block, isPublicBody: Boolean, isSingleExprBody: Boolean)] = {
    opt(arobase ::: kw(Public)) ::: block map {
      case optPublic ^: body => (body = body, isPublicBody = optPublic.isDefined, isSingleExprBody = false)
    }
  } OR {
    assig ::: opt(arobase ::: kw(Public)) ::: concreteExpr map {
      case optPublic ^: expr =>
        val body = Block(List(
          ReturnExpr(Some(expr)).withDesugaringSource(expr)
        )).withDesugaringSource(expr)
        (body = body, isPublicBody = optPublic.isDefined, isSingleExprBody = false)
    }
  }

  private lazy val funParamTree: P[FunctionParam] = withDescription("a function parameter") {
    simpleParamTree OR varParamTree OR thisParam
  }

  private lazy val classParamTreeWithOptDefault: P[(ClassParam, Option[Expr])] = withDescription("a class parameter") {
    (simpleParamTree OR valParamTree OR varParamTree OR publicParam) ::: opt(assig ::: concreteExpr) map {
      case paramTree ^: defaultInitOpt => (paramTree, defaultInitOpt)
    }
  }

  private lazy val dataclassParamTree = withDescription("a data class parameter") {
    valParamTree
  }

  private lazy val valParamTree = {
    kw(Val).ignored ::: funOrVarId ::: colon ::: typeTree map {
      case paramName ^: tpe => ValParam(paramName, tpe)
    }
  }

  private lazy val varParamTree = kw(Var).ignored ::: funOrVarId ::: colon ::: typeTree map {
    case paramName ^: tpe => VarParam(paramName, tpe)
  }

  private lazy val simpleParamTree = funOrVarId ::: colon ::: typeTree map {
    case paramName ^: tpe => SimpleParam(paramName, tpe)
  }

  private lazy val thisParam: P[ThisParam] = {
    kw(This).ignored ::: opt(colon ::: typeTree) map {
      case tpeOpt => ThisParam(tpeOpt)
    }
  }

  private lazy val publicParam: P[PublicParam] = {
    kw(Public).ignored ::: opt(kw(Val)) ::: funOrVarId ::: colon ::: typeTree map {
      case optVal ^: id ^: tpe =>
        optVal.foreach { _ =>
          er.warn(s"$Val after $Public is redundant", tpe.getPosition)
        }
        PublicParam(id, tpe)
    }
  }

  private lazy val dataclassParamWithOptDefault: P[(DataclassParam, Option[Expr])] = dataclassParamTree ::: opt(assig ::: concreteExpr) map {
    case paramTree ^: defaultOpt => (paramTree, defaultOpt)
  }

  private lazy val encapsulatedFields = repeatWithEnd(encapsulatedFieldDef.recover(fieldsRecoveryStrategy), statementSep).map(_.flatten)

  private lazy val functions = repeat((funDef ::: maybeSemicolon).recover(topLevelRecoveryStrategy)).map(_.flatten)

  private lazy val methodsListOpt: P[List[FunDef]] = {
    opt(openBrace ::: functions ::: closeBrace) map {
      case None => List.empty
      case Some(methods) => methods
    }
  }

  private lazy val fieldsAndMethodsListOpt: P[(List[EncapsulatedFieldDef], List[FunDef])] = {
    opt(openBrace ::: encapsulatedFields ::: functions ::: closeBrace) map {
      case None => (List.empty, List.empty)
      case Some(fields ^: methods) => (fields, methods)
    }
  }

  private lazy val supertypesListOpt = {
    opt(colon ::: repeatWithSepNonZero(nominalTypeTree, comma)) map {
      case None => List.empty
      case Some(allSupertypes) =>
        allSupertypes.flatMap {
          case primitiveTypeTree: PrimitiveTypeTree =>
            er.report(Err(Parsing, "subclassing a primitive type is forbidden", primitiveTypeTree.getPosition))
            None
          case namedTypeTree@NamedTypeTree(name, typeArgs, args) if args.nonEmpty =>
            er.report(Err(Parsing, "supertypes cannot take value arguments", namedTypeTree.getPosition))
            None
          case namedTypeTree: NamedTypeTree => Some(namedTypeTree)
        }
    }
  }

  private lazy val possiblyNegativeNumericLiteralValue: FinalTreeParser[NumericLiteral] = {
    (nonNegativeNumericLiteralValue OR (op(Minus) ::: nonNegativeNumericLiteralValue)) map {
      case _ ^: IntLit(value) => IntLit(-value)
      case _ ^: DoubleLit(value) => DoubleLit(-value)
      case lit: NumericLiteral => lit
    }
  }

  private lazy val parenthesizedOrClosureTypeTree = parenthesizedOrImpureClosureTypeTree OR pureClosureTypeTree

  private lazy val parenthesizedOrImpureClosureTypeTree = recursive {
    openParenth ::: {
      {
        typeTree ::: ((op(ClosingParenthesis) ::: opt(`->` ::: typeTree)) or (comma ::: repeatWithSep(typeTree, comma) ::: closeParenth ::: `->` ::: typeTree)) map {
          case tpe ^: Left((closingParenth: Operator) ^: None) => tpe
          case singleParamType ^: Left((closingParenth: Operator) ^: Some(resultType: TypeTree)) => ClosureTypeTree(List(singleParamType), resultType, enforcedPure = false)
          case headParamType ^: Right((otherParamTypes: List[TypeTree]) ^: (resultType: TypeTree)) => ClosureTypeTree(headParamType :: otherParamTypes, resultType, enforcedPure = false)
        }
      } OR {
        closeParenth ::: `->` ::: typeTree map {
          case retType => ClosureTypeTree(List.empty, retType, enforcedPure = false)
        }
      }
    }
  }

  private lazy val pureClosureTypeTree = kw(Pure).ignored ::: openParenth ::: repeatWithSep(typeTree, comma) ::: closeParenth ::: -> ::: typeTree map {
    case paramTypes ^: resultType => ClosureTypeTree(paramTypes, resultType, enforcedPure = true)
  }

  private lazy val intRangeTypeTree = openBracket ::: opt(dependentExpr) ::: dotDot ::: opt(opt(op(LessThan)) ::: dependentExpr) ::: closeBracket map {
    case lowOpt ^: Some(ltOpt ^: ub) => IntRangeTypeTree(lowOpt, Some(ub), upperIncluded = ltOpt.isEmpty)
    case lowOpt ^: None => IntRangeTypeTree(lowOpt, None, upperIncluded = false)
  }

  private def setTypeTree[E <: Expr](setElem: P[E]): P[SetTypeTree] =
    openBrace ::: repeatWithSepNonZero(setElem, comma) ::: closeBrace map (SetTypeTree(_))

  private lazy val typeTree = withDescription("a type") {
    recursive {
      unionTypeTree OR capabilityTypeTree
    }
  }

  private lazy val unionTypeTree: P[TypeTree] = withDescription("a union type") {
    recursive {
      repeatWithSepNonZero(intersectionTypeTree, verticalBar) map {
        case List(singleType) => singleType
        case types => UnionTypeTree(types)
      }
    }
  }

  private lazy val intersectionTypeTree: P[TypeTree] = withDescription("an intersection type") {
    recursive {
      repeatWithSepNonZero(simpleTypeTree OR ternaryTypeTree, ampersand) map {
        case List(singleType) => singleType
        case types => IntersectionTypeTree(types)
      }
    }
  }

  private lazy val capabilityTypeTree: P[CapabilityTypeTree] = withDescription("a capability type") {
    recursive {
      kw(Cap).ignored ::: typeIdentifier ::: typeArgsListOpt map {
        case effectId ^: typeArgsOpt => CapabilityTypeTree(effectId, typeArgsOpt.getOrElse(List.empty))
      }
    }
  }

  private lazy val ternaryTypeTree: P[TypeTree] = withDescription("a ternary type") {
    recursive {
      kw(If).ignored ::: controlFlowCondition ::: typeTree ::: kw(Else).ignored ::: typeTree map {
        case cond ^: leftType ^: rightType => TernaryTypeTree(cond, leftType, rightType)
      }
    }
  }

  private lazy val simpleTypeTree: P[TypeTree] = withDescription("a simple type") {
    recursive {
      typeTreeWithoutPredOrQMark ::: opt(op(QuestionMark) OR kw(With).ignored ::: dependentExpr OR op(BackSlash).ignored ::: setTypeTree(dependentExpr)) map {
        case baseType ^: None => baseType
        case baseType ^: Some(_: Operator) => NullableTypeTree(baseType)
        case baseType ^: Some(predicate: Expr) => RefinedTypeTree(baseType, predicate)
        case baseType ^: Some(SetTypeTree(elems)) => NegativeSetTypeTree(baseType, elems)
      }
    }
  }

  private lazy val typeTreeWithoutPredOrQMark: P[TypeTree] = withDescription("a base type") {
    recursive {
      nominalTypeTree OR intRangeTypeTree OR setTypeTree(possiblyNegativeNumericLiteralValue OR nonNumericLiteralValue) OR parenthesizedOrClosureTypeTree
    }
  }

  private lazy val typeArgsListOpt = opt(openBracket ::: repeatWithSep(typeTree, comma) ::: closeBracket)

  private lazy val nominalTypeTree: P[NominalTypeTree] = withDescription("a named type") {
    recursive {
      typeIdentifier ::: typeArgsListOpt ::: opt(openParenth ::: repeatWithSepNonZero(dependentExpr, comma) ::: closeParenth) map {
        case baseTypeName ^: typeArgsOpt ^: paramsOpt =>
          val primTypeOpt = Types.primTypeFor(baseTypeName).map(PrimitiveTypeTree(_))
          if (primTypeOpt.isDefined && typeArgsOpt.exists(_.nonEmpty)) {
            er.report(Err(Parsing, "primitive types cannot take type parameters", typeArgsOpt.get.head.getPosition))
          }
          primTypeOpt.getOrElse(NamedTypeTree(baseTypeName, typeArgsOpt.getOrElse(Nil), paramsOpt.getOrElse(Nil)))
      }
    }
  }

  private lazy val statsSeq = repeatWithEnd(stat.recover(statRecoveryStrategy), statementSep).map(_.flatten)

  private lazy val block: P[Block] = withDescription("a block") {
    recursive {
      openBrace ::: statsSeq ::: closeBrace map {
        stats => Block(stats)
      }
    }
  }

  private lazy val lValueOrAssig = withDescription("an expression or an assignment") {
    recursive {
      noControlFlowExpr(using ExprMode.ConcreteExpr) ::: opt(assignmentOperator ::: concreteExpr) map {
        case singleExpr ^: None => singleExpr
        case lhs ^: Some(Assig ^: rhs) => VarAssig(lhs, rhs)
        case lhs ^: Some(op ^: rhs) => VarModif(lhs, rhs, Operators.assigOperators.apply(op))
      }
    }
  }

  private lazy val assignmentStat = withDescription("an assignment") {
    recursive {
      concreteExpr ::: assignmentOperator ::: concreteExpr map {
        case lhs ^: Assig ^: rhs => VarAssig(lhs, rhs)
        case lhs ^: operator ^: rhs => VarModif(lhs, rhs, Operators.assigOperators.apply(operator))
      }
    }
  }

  private lazy val concreteExpr = expr(using ExprMode.ConcreteExpr)

  private lazy val dependentExpr = expr(using ExprMode.DependentExpr)

  private def expr(using ExprMode): P[Expr] = withDescription("an expression") {
    recursive {
      simpleExpr OR closure
    }
  }

  private lazy val unparenthesizedClosureParamsList = repeatWithSep(funOrVarId ::: opt(colon ::: typeTree), comma).map(_.toPairs)

  private lazy val closure: P[ClosureDef] = recursive {

    val isArgsList: PartialFunction[List[Token], Boolean] = {
      case FirstLowercaseIdentifierToken(_) :: OperatorToken(Comma | Colon | RightArrow) :: _ => true
    }

    openBrace ::: branch(_.lookahead(2)(isArgsList), (unparenthesizedClosureParamsList OR openParenth ::: unparenthesizedClosureParamsList ::: closeParenth) ::: `->` ::: closureBody, closureBody) ::: closeBrace map {
      case params ^: bodySeq => ClosureDef(params, bodySeq)
      case bodySeq: Sequence => ClosureDef(List(ItId -> None), bodySeq)
    }
  }

  private lazy val controlFlowExpr = returnExpr OR panicExpr OR ifExpression OR tryWith OR resumeExpr

  private def simpleExpr(using ExprMode): P[Expr] = noControlFlowExpr OR controlFlowExpr

  private def noControlFlowExpr(using ExprMode): P[Expr] = {
    recursive {
      BinaryOperatorsParser.buildFrom(Operator.operatorsByDecreasingPrecedence, binopArg)
    }
  }

  private def noBinopExpr(using ExprMode) = recursive {
    opt(unaryOperator) ::: selectOrIndexingChain map {
      case Some(Minus) ^: IntLit(value) => IntLit(-value)
      case Some(Minus) ^: DoubleLit(value) => DoubleLit(-value)
      case Some(unOp) ^: operand => UnaryOp(unOp, operand)
      case None ^: simpleExpr => simpleExpr
    }
  }

  private def binopArg(using ExprMode) = recursive {
    (noBinopExpr ::: opt(((kw(As) OR kw(Is)) ::: typeTree) OR doubleExclMark)) map {
      case expression ^: None => expression
      case expression ^: Some(As ^: (tp: TypeTree)) => Cast(expression, tp)
      case expression ^: Some(Is ^: (tp: TypeTree)) => TypeTest(expression, tp)
      case expression ^: Some((_: Operator)) => HybridCast(expression)
      case _ => assert(false)
    }
  }

  private def argumentsList(using exprMode: ExprMode): P[List[Expr]] = withDescription("a list of arguments") {
    recursive {
      val simpleList = openParenth ::: repeatWithSep(expr, comma) ::: closeParenth
      val actualList = exprMode match {
        case ExprMode.DependentExpr => simpleList
        case ExprMode.ConcreteExpr => simpleList ::: repeat(closure) OR repeatNonZero(closure)
      }
      actualList map {
        case regularArgs ^: infixArgs => regularArgs ++ infixArgs
        case args: List[Expr] => args
      }
    }
  }

  private lazy val typeParamsWithoutVarianceListOpt = {
    opt(openBracket ::: repeatWithSepNonZero(typeParamWithoutVariance, comma) ::: closeBracket) map (_.getOrElse(List.empty))
  }

  private lazy val typeParamWithoutVariance = highName ::: opt(colon ::: typeTree) ::: opt(kw(Super).ignored ::: typeTree) map {
    case id ^: upperBoundOpt ^: lowerBoundOpt =>
      TypeParamWithoutVariance(id, upperBoundOpt, lowerBoundOpt)
  }

  private lazy val typeParamsPossiblyWithVarianceListOpt = {
    opt(openBracket ::: repeatWithSepNonZero(typeParamPossiblyWithVariance, comma) ::: closeBracket) map (_.getOrElse(List.empty))
  }

  private lazy val typeParamPossiblyWithVariance = opt(kw(In, Out)) ::: highName ::: opt(colon ::: typeTree) ::: opt(kw(Super).ignored ::: typeTree) map {
    case varianceSymbolOpt ^: typeParamName ^: upperBoundOpt ^: lowerBoundOpt =>
      val variance = varianceSymbolOpt match {
        case Some(Out) => Variance.Covariant
        case Some(In) => Variance.Contravariant
        case Some(_) => assert(false)
        case None => Variance.Invariant
      }
      TypeParamWithVariance(typeParamName, variance, upperBoundOpt, lowerBoundOpt)
  }

  private lazy val thisRef = kw(This) map (_ => ThisRef())

  private lazy val itRef = kw(It) map (_ => ItRef())

  private lazy val objectRef = typeIdentifier map (ObjectRef(_))

  private lazy val varRef = funOrVarId map (name => VariableRef(name))

  private def arrayLiteral(using ExprMode) = withDescription("an array literal") {
    recursive {
      openBracket ::: repeatWithSep(expr, comma) ::: closeBracket map { elems =>
        ArrayLiteral(elems)
      }
    }
  }

  private def atomicExpr(using ExprMode): P[Expr] = recursive {
    varRef OR thisRef OR itRef OR nonNegativeNumericLiteralValue OR nonNumericLiteralValue OR nullRef OR objectRef OR arrayLiteral OR doExpr OR parenthesizedExpr
  }

  private def selectOrIndexingChain(using exprMode: ExprMode) = recursive {

    def maybeWithTypeAnnot(typeAnnotOpt: Option[TypeTree])(afterSelectsFolding: Expr): Expr = {
      typeAnnotOpt match {
        case Some(tpe) => TypeAscription(afterSelectsFolding, tpe)
        case None => afterSelectsFolding
      }
    }

    atomicExpr ::: opt(typeArgsListOpt ::: argumentsList) ::: repeat(dot ::: funOrVarId ::: opt(typeArgsListOpt ::: argumentsList)) ::: opt(colon ::: typeTree) map {
      case atExpr ^: directArgsOpt ^: (selects: List[NormalFunOrVarId ^: Option[Option[List[TypeTree]] ^: List[Expr]]]) ^: typeAnnotOpt =>
        maybeWithTypeAnnot(typeAnnotOpt) {
          val beginning = directArgsOpt match {
            case Some(typeArgsOpt ^: args) =>
              Call(atExpr, typeArgsOpt.getOrElse(List.empty), args).setPosition(atExpr.getPosition)
            case None => atExpr
          }
          selects.foldLeft(beginning) {
            case (rec, id ^: None) => Select(rec, id)
            case (rec, id ^: Some(typeArgsOpt ^: args)) => Call(Select(rec, id).setPosition(atExpr.getPosition), typeArgsOpt.getOrElse(List.empty), args).setPosition(rec.getPosition)
          }
        }
    }
  }

  private def parenthesizedExpr(using ExprMode) = recursive {
    openParenth ::: expr ::: closeParenth
  }

  private lazy val doExpr = withDescription(s"a $Do expression") {
    recursive {
      kw(Do).ignored ::: varRef ::: openParenth ::: repeatWithSep(concreteExpr, comma) ::: closeParenth map {
        case capabilityExpr ^: args => DoExpr(capabilityExpr, args)
      }
    }
  }

  private lazy val stat: P[Statement] = withDescription("a statement") {
    lValueOrAssig OR controlFlowExpr OR valDef OR varDef OR whileLoop OR forLoop
  }

  private lazy val valDef = withDescription("a value declaration") {
    kw(Val).ignored ::: funOrVarId ::: opt(colon ::: typeTree) ::: opt(assig ::: concreteExpr) map {
      case valName ^: optType ^: rhsOpt => LocalDef(valName, optType, rhsOpt, ReassigPermission.Val)
    }
  }

  private lazy val varDef = withDescription("a variable declaration") {
    kw(Var).ignored ::: funOrVarId ::: opt(colon ::: typeTree) ::: opt(assig ::: concreteExpr) map {
      case varName ^: optType ^: rhsOpt => LocalDef(varName, optType, rhsOpt, ReassigPermission.Var)
    }
  }

  private lazy val whileLoop = withDescription(s"a $While loop") {
    recursive {
      kw(While).ignored ::: controlFlowCondition ::: block map {
        case cond ^: body => WhileLoop(cond, body)
      }
    }
  }

  private lazy val cStyleForLoopHeaderWithoutParenth: P[(List[LocalDef], Expr, List[Assignment])] = {
    repeatWithSep(valDef OR varDef, comma) ::: semicolon ::: concreteExpr ::: semicolon ::: repeatWithSep(assignmentStat, comma) map {
      case initStats ^: cond ^: stepStats => (initStats, cond, stepStats)
    }
  }

  private lazy val foreachLoopHeaderWithoutParenth: P[(VariableRef, Expr)] = {
    varRef ::: kw(In).ignored ::: concreteExpr map {
      case elemVar ^: iteratedExpr => (elemVar, iteratedExpr)
    }
  }

  private lazy val forLoop = withDescription(s"a $For loop") {
    recursive {
      kw(For).ignored ::: (openParenth ::: (cStyleForLoopHeaderWithoutParenth or foreachLoopHeaderWithoutParenth) ::: closeParenth) ::: block map {
        case Left(initStats, cond, stepStats) ^: body => CStyleForLoop(initStats, cond, stepStats, body)
        case Right(elemVarId, iteratedExpr) ^: body => ForeachLoop(elemVarId, iteratedExpr, body)
      }
    }
  }

  private lazy val controlFlowCondition: P[Expr] = opt(op(ExclamationMark)) ::: (openParenth ::: concreteExpr ::: closeParenth OR varRef) map {
    case Some(exclMark) ^: expr => UnaryOp(exclMark, expr)
    case None ^: expr => expr
  }

  private lazy val ifExpression = withDescription(s"an $If expression") {
    recursive {
      kwPos(If) ::: controlFlowCondition ::: ifBranch ::: opt(kw(Else).ignored ::: ifBranch) map {
        case (_, ifKwPos) ^: cond ^: thenBr ^: elseBrOpt =>
          val missingElse = MissingElse()
          val ifExpr = IfExpr(cond, thenBr, elseBrOpt.getOrElse(missingElse)).setPosition(ifKwPos)
          missingElse.withDesugaringSource(ifExpr)
          ifExpr
      }
    }
  }

  private lazy val ifBranch: P[Sequence] = simpleExpr(using ExprMode.ConcreteExpr) OR (openBrace ::: statsSeq ::: closeBrace) map {
    case stats: List[Statement] => mkSequence(stats)
    case branchResult: Expr => Sequence(List.empty, branchResult)
  }

  private lazy val tryWith: P[TryWith] = withDescription(s"a $Try expression") {
    recursive {
      kw(Try).ignored ::: verticalBar ::: funOrVarId ::: verticalBar ::: openBrace ::: statsSeq ::: closeBrace ::: kw(With).ignored
        ::: typeIdentifier ::: typeArgsListOpt ::: opt(openParenth ::: repeatWithSep(funOrVarId, comma) ::: closeParenth)
        ::: openBrace ::: statsSeq ::: closeBrace map {
        case capabilityId ^: bodyStats ^: effectName ^: tArgsOpt ^: argsOpt ^: handlerStats =>
          TryWith(capabilityId, mkSequence(bodyStats), effectName, tArgsOpt.getOrElse(List.empty), argsOpt.getOrElse(List.empty), mkSequence(handlerStats))
      }
    }
  }

  private lazy val resumeExpr: P[ResumeExpr] = withDescription(s"a $Resume expression") {
    recursive {
      kw(Resume).ignored ::: opt(concreteExpr) map (ResumeExpr(_))
    }
  }

  private lazy val closureBody: P[Sequence] = statsSeq.map(mkSequence) map {
    case seq@Sequence(stats, result) if containsDirectReturn(result) => seq
    case seq@Sequence(stats, result) => Sequence(stats, ReturnExpr(Some(result)).withDesugaringSource(seq))
  }

  private lazy val returnExpr = withDescription(s"a $Return statement") {
    kw(Return).ignored ::: opt(concreteExpr) map (optRetVal => ReturnExpr(optRetVal))
  }

  private lazy val panicExpr = withDescription(s"a $Panic expression") {
    kw(Panic).ignored ::: concreteExpr map PanicExpr.apply
  }

  extension [L, R](params: List[L ^: R]) private def toPairs: List[(L, R)] = {
    params.map { case id ^: tpe => (id, tpe) }
  }

  private def mkSequence(stats: List[Statement]): Sequence = stats.lastOption match {
    case Some(last: Expr) => Sequence(stats.init, last)
    case Some(stat) =>
      Sequence(stats, UnitLit().setPosition(stat.getPosition))
    case None =>
      Sequence(List.empty, UnitLit().setPosition(parsingIterator.current.position))
  }

  private def containsDirectReturn(ast: Ast): Boolean = boundary {
    ast.partialPreorderWalk {
      case _: ReturnExpr => boundary.break(true)
      case _: ClosureDef => false
    }
    false
  }

  private def statRecoveryStrategy(tok: Token): Boolean = tok.isOperator(Semicolon, ClosingBrace) || tok == EndlToken

  private def fieldsRecoveryStrategy(tok: Token): Boolean = statRecoveryStrategy(tok) || tok.isKeyword(Val, Var)

  private def topLevelRecoveryStrategy(tok: Token): Boolean =
    tok.isKeyword(Package, Import, Typealias, Class, Object, Interface, Sealed, Data, Fun, Pure, Private, Open)

  override def apply(input: (List[PositionedToken], String)): Source = {
    val (positionedTokens, srcName) = input
    if (positionedTokens.isEmpty) {
      Source(None, List.empty, List.empty)
    } else {
      parsingIterator = ParsingIterator.from(positionedTokens)
      try {
        val srcUnit = source.extract(parsingIterator).setName(srcName)
        statsCollectorOpt.foreach(_.scanSource(srcUnit))
        srcUnit
      } catch {
        case ParsingMismatchSignal() => Source(None, List.empty, List.empty)
      }
    }
  }

  private enum ExprMode {
    case DependentExpr, ConcreteExpr
  }

}
