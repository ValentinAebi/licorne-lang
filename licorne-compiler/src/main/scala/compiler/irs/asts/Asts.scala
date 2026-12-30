package compiler.irs.asts

import compiler.identifiers.{FunOrVarId, ThisId, TypeIdentifier}
import compiler.lang.*
import compiler.lang.Types.PrimitiveType
import compiler.reporting.Position


object Asts {

  sealed abstract class Ast {
    // Positions are propagated by the TreeParser
    // Each AST is assigned the position of its leftmost token (by the map method of TreeParser)
    private val position = new OptionalAttribute[Position]
    private val desugaringSource = new OptionalAttribute[Ast]

    def withDesugaringSource(desugaringSource: Ast): this.type = {
      setDesugaringSource(desugaringSource)
      position.setOpt(desugaringSource.getPosition)
      this
    }

    def originalAst: Ast = desugaringSource.getOpt match {
      case Some(source) => source.originalAst
      case None => this
    }

    def traverseDesugaringSources: Iterator[Ast] = {
      val init = this
      new Iterator[Ast] {
        private var _next = Option(init)

        override def hasNext: Boolean = _next.isDefined

        override def next(): Ast = {
          val prev = _next.get
          _next = prev.getDesugaringSource
          prev
        }
      }
    }

    def setPosition(pos: Position): this.type = {
      position.set(pos)
      this
    }

    def setPosition(posOpt: Option[Position]): this.type = {
      position.setOpt(posOpt)
      this
    }

    export position.getOpt as getPosition

    export desugaringSource.set as setDesugaringSource
    export desugaringSource.getOpt as getDesugaringSource

    // FIXME check all implementations of children
    def children: List[Ast]

    final def preorderWalk(f: PartialFunction[Ast, Unit]): Unit =
      partialPreorderWalk(f.andThen(_ => true))

    /**
     * @param f should return `false` if the current node's children should not be visited
     */
    final def partialPreorderWalk(f: PartialFunction[Ast, Boolean]): Unit =
      preorderWalkImpl(f.lift)

    private def preorderWalkImpl(f: Ast => Option[Boolean]): Unit = {
      val traverseChildren = f.apply(this).getOrElse(true)
      if (traverseChildren) {
        children.foreach(_.preorderWalkImpl(f))
      }
    }
  }

  sealed abstract class Statement extends Ast

  sealed abstract class Expr extends Statement

  /**
   * Code source (most of the time a file)
   */
  final case class Source(pkgDeclOpt: Option[PackageDecl], imports: List[ImportStat], defs: List[TopLevelDef]) extends Ast {
    private var name: String = "<missing name>"

    override def children: List[Ast] = imports ++ defs

    def setName(name: String): Source = {
      this.name = name
      this
    }

    def getName: String = name
  }

  /**
   * Block (scope):
   * {{{
   *   {
   *    ...
   *   }
   * }}}
   */
  final case class Block(var stats: List[Statement]) extends Statement {
    override def children: List[Ast] = stats
  }

  final case class PackageDecl(nameParts: List[String]) extends Ast {
    override def children: List[Ast] = Nil
  }

  sealed trait ImportStat extends Ast

  final case class FunctionsImportStat(receiverObj: TypeIdentifier, funIdsWithAliasOpt: Option[List[(FunOrVarId, Option[FunOrVarId])]]) extends ImportStat {
    def isWildcardImport: Boolean = funIdsWithAliasOpt.isEmpty

    override def children: List[Ast] = Nil
  }

  final case class TypeImportStat(imported: TypeIdentifier, aliasOpt: Option[String]) extends ImportStat {
    override def children: List[Ast] = Nil
  }

  sealed abstract class TopLevelDef extends Ast {
    def name: String

    def typeParams: List[TypeParam]

    var visibility: TypeVisibility
  }

  sealed trait TypeDefTree extends TopLevelDef {
    def description: String

    def functions: List[FunDef]

    def directSupertypes: List[NamedTypeTree]
  }

  sealed trait EncapsulatedTypeDefTree extends TypeDefTree

  sealed trait UnencapsulatedTypeDefTree extends TypeDefTree

  final case class InterfaceDef(
                                 name: String,
                                 typeParams: List[TypeParamWithVariance],
                                 functions: List[FunDef],
                                 directSupertypes: List[NamedTypeTree],
                                 var visibility: TypeVisibility
                               ) extends EncapsulatedTypeDefTree {
    override def description: String = s"interface $name"

    override def children: List[Ast] = typeParams ++ functions ++ directSupertypes
  }

  final case class ObjectDef(
                              name: String,
                              functions: List[FunDef],
                              directSupertypes: List[NamedTypeTree],
                              var visibility: TypeVisibility
                            ) extends EncapsulatedTypeDefTree {
    override def description: String = s"object $name"

    override def typeParams: List[TypeParamWithVariance] = Nil

    override def children: List[Ast] = functions ++ directSupertypes
  }

  final case class ClassDef(
                             name: String,
                             typeParams: List[TypeParamWithVariance],
                             params: List[(ClassParam, Option[Expr])],
                             encapsulatedFields: List[EncapsulatedFieldDef],
                             functions: List[FunDef],
                             directSupertypes: List[NamedTypeTree],
                             var visibility: TypeVisibility
                           ) extends EncapsulatedTypeDefTree {
    override def description: String = s"class $name"

    override def children: List[Ast] = typeParams ++ params.flatMap((p, initOpt) => List(p) ++ initOpt) ++ encapsulatedFields ++ functions ++ directSupertypes
  }

  final case class SealedInterfaceDef(
                                       name: String,
                                       typeParams: List[TypeParamWithVariance],
                                       functions: List[FunDef],
                                       directSupertypes: List[NamedTypeTree],
                                       var visibility: TypeVisibility
                                     ) extends UnencapsulatedTypeDefTree {
    override def description: String = s"sealed interface $name"

    override def children: List[Ast] = typeParams ++ functions ++ directSupertypes
  }

  final case class DataClassDef(
                                 name: String,
                                 typeParams: List[TypeParamWithVariance],
                                 fields: List[(DataclassParam, Option[Expr])],
                                 functions: List[FunDef],
                                 directSupertypes: List[NamedTypeTree],
                                 var visibility: TypeVisibility
                               ) extends UnencapsulatedTypeDefTree {
    override def description: String = s"data class $name"

    override def children: List[Ast] = typeParams ++ fields.flatMap((p, initOpt) => List(p) ++ initOpt) ++ functions ++ directSupertypes
  }

  final case class FunDef(
                           id: FunOrVarId,
                           typeParams: List[TypeParamWithoutVariance],
                           params: List[FunctionParam],
                           optRetType: Option[TypeTree],
                           optPrecond: Option[Expr],
                           bodyOpt: Option[Block],
                           visibility: FuncVisibility,
                           overridability: Overridability,
                           purity: Purity,
                           bodyIsPublished: Boolean
                         ) extends Ast {
    override def children: List[Ast] = typeParams ++ params ++ optRetType.toList ++ optPrecond.toList ++ bodyOpt
  }

  final case class TypeAliasDef(
                                 name: String,
                                 typeParams: List[TypeParamWithVariance],
                                 params: List[SimpleParam],
                                 rhs: TypeTree,
                                 var visibility: TypeVisibility,
                                 isOpaque: Boolean
                               ) extends TopLevelDef {
    override def children: List[Ast] = typeParams ++ params :+ rhs
  }

  final case class EffectDef(
                              name: String,
                              typeParams: List[TypeParamWithoutVariance],
                              params: List[SimpleParam],
                              resumeTypeOpt: Option[TypeTree],
                              var visibility: TypeVisibility
                            ) extends TopLevelDef {
    override def children: List[Ast] = typeParams ++ params ++ resumeTypeOpt
  }

  sealed trait Param extends Ast {
    def paramId: FunOrVarId
  }

  sealed trait ClassParam extends Param {
    def paramTypeTree: TypeTree
  }

  sealed trait FunctionParam extends Param {
    val paramId: FunOrVarId
    val paramTypeTreeOpt: Option[TypeTree]
  }

  sealed trait DataclassParam extends Param {
    val paramId: FunOrVarId
    val paramTypeTree: TypeTree
  }

  sealed trait NonThisFunctionParam extends FunctionParam {
    val paramTypeTree: TypeTree
    override val paramTypeTreeOpt: Option[TypeTree] = Some(paramTypeTree)
  }

  final case class ValParam(paramId: FunOrVarId, paramTypeTree: TypeTree) extends ClassParam, DataclassParam {
    override def children: List[Ast] = List(paramTypeTree)
  }

  final case class VarParam(paramId: FunOrVarId, paramTypeTree: TypeTree) extends ClassParam, NonThisFunctionParam {
    override def children: List[Ast] = List(paramTypeTree)
  }

  final case class PublicParam(paramId: FunOrVarId, paramTypeTree: TypeTree) extends ClassParam {
    override def children: List[Ast] = List(paramTypeTree)
  }

  final case class SimpleParam(paramId: FunOrVarId, paramTypeTree: TypeTree) extends ClassParam, DataclassParam, NonThisFunctionParam {
    override def children: List[Ast] = List(paramTypeTree)
  }

  final case class ThisParam(paramTypeTreeOpt: Option[TypeTree]) extends FunctionParam {
    override val paramId: FunOrVarId = ThisId

    override def children: List[Ast] = paramTypeTreeOpt.toList
  }

  final case class EncapsulatedFieldDef(fieldId: FunOrVarId, fieldTypeTreeOpt: Option[TypeTree], initValue: Expr, isReassignable: Boolean) extends Ast {
    override def children: List[Ast] = fieldTypeTreeOpt.toList :+ initValue
  }

  sealed trait TypeParam extends Ast

  final case class TypeParamWithoutVariance(name: String, upperBoundOpt: Option[TypeTree], lowerBoundOpt: Option[TypeTree]) extends TypeParam {
    override def children: List[Ast] = upperBoundOpt.toList ++ lowerBoundOpt
  }

  final case class TypeParamWithVariance(name: String, variance: Variance, upperBoundOpt: Option[TypeTree], lowerBoundOpt: Option[TypeTree]) extends TypeParam {
    override def children: List[Ast] = upperBoundOpt.toList ++ lowerBoundOpt
  }

  final case class LocalDef(
                             localName: FunOrVarId,
                             optTypeAnnot: Option[TypeTree],
                             rhsOpt: Option[Expr],
                             reassigStatus: ReassigPermission
                           ) extends Statement {
    override def children: List[Ast] = optTypeAnnot.toList ++ rhsOpt
  }

  sealed abstract class Literal extends Expr {
    final override def children: List[Ast] = Nil
  }

  sealed trait NumericLiteral extends Literal

  sealed trait NonNumericLiteral extends Literal

  /**
   * Integer literal
   */
  final case class IntLit(value: Int) extends NumericLiteral

  /**
   * Double literal
   */
  final case class DoubleLit(value: Double) extends NumericLiteral

  final case class UnitLit() extends NonNumericLiteral

  /**
   * Char literal
   */
  final case class CharLit(value: Char) extends NonNumericLiteral

  /**
   * Bool (boolean) literal
   */
  final case class BoolLit(value: Boolean) extends NonNumericLiteral

  /**
   * String literal
   */
  final case class StringLit(value: String) extends NonNumericLiteral

  final case class NullRef() extends Expr {
    override def children: List[Ast] = List.empty
  }

  final case class ArrayLiteral(elems: List[Expr]) extends Expr {
    override def children: List[Ast] = elems
  }

  /**
   * Occurrence of a variable (`val`, `var`, function parameter, etc.)
   */
  final case class VariableRef(name: FunOrVarId) extends Expr {
    override def children: List[Ast] = Nil
  }

  final case class ThisRef() extends Expr {
    override def children: List[Ast] = Nil
  }

  final case class ItRef() extends Expr {
    override def children: List[Ast] = Nil
  }

  final case class ObjectRef(objectName: TypeIdentifier) extends Expr {
    override def children: List[Ast] = Nil
  }

  final case class TypeAscription(expr: Expr, tpe: TypeTree) extends Expr {
    override def children: List[Ast] = List(expr, tpe)
  }

  /**
   * Function call: `callee(args)`
   */
  final case class Call(callee: Expr, typeArgs: List[TypeTree], args: List[Expr]) extends Expr {
    override def children: List[Ast] = callee :: typeArgs ++ args
  }
  
  final case class DoExpr(capability: VariableRef, args: List[Expr]) extends Expr {
    override def children: List[Ast] = capability :: args
  }

  final case class UnaryOp(operator: Operator, operand: Expr) extends Expr {
    override def children: List[Ast] = List(operand)
  }

  final case class BinaryOp(lhs: Expr, operator: Operator, rhs: Expr) extends Expr {
    override def children: List[Ast] = List(lhs, rhs)
  }

  final case class Select(lhs: Expr, selected: FunOrVarId) extends Expr {
    override def children: List[Ast] = List(lhs)
  }

  final case class ClosureDef(params: List[(FunOrVarId, Option[TypeTree])], body: Sequence) extends Expr {
    override def children: List[Ast] = params.flatMap(_._2) :+ body
  }

  sealed abstract class Assignment extends Statement {
    def rhs: Expr

    def lhs: Expr
  }

  final case class VarAssig(lhs: Expr, rhs: Expr) extends Assignment {
    override def children: List[Ast] = List(lhs, rhs)
  }

  object VarAssig {

    def apply(lhs: Expr, typeAnnotOpt: Option[TypeTree], rhs: Expr): VarAssig = {
      val newLhs = typeAnnotOpt match {
        case Some(tpe) => TypeAscription(lhs, tpe).setPosition(lhs.getPosition)
        case None => lhs
      }
      new VarAssig(newLhs, rhs)
    }

    def unapply(assig: VarAssig): (Expr, Option[TypeTree], Expr) = {
      assig.lhs match {
        case TypeAscription(expr, tpe) => (expr, Some(tpe), assig.rhs)
        case _ => (assig.lhs, None, assig.rhs)
      }
    }

  }

  /**
   * In-place mutation, e.g. `x += 1`
   *
   * @param op the operator <b>without =</b>, e.g. `+` for a `+=` statement
   */
  final case class VarModif(lhs: Expr, rhs: Expr, op: Operator) extends Assignment {
    override def children: List[Ast] = List(lhs, rhs)
  }

  object VarModif {
    def unapply(varModif: VarModif): (Expr, Option[TypeTree], Expr, Operator) = {
      varModif.lhs match {
        case TypeAscription(expr, tpe) => (expr, Some(tpe), varModif.rhs, varModif.op)
        case _ => (varModif.lhs, None, varModif.rhs, varModif.op)
      }
    }
  }

  final case class IfExpr(cond: Expr, thenBr: Sequence, elseBr: Sequence | MissingElse) extends Expr {
    override def children: List[Ast] = List(cond, thenBr, elseBr)
  }

  final case class MissingElse() extends Expr {
    override def children: List[Ast] = List.empty
  }

  final case class Sequence(stats: List[Statement], result: Expr) extends Expr {
    override def children: List[Ast] = stats :+ result
  }

  sealed abstract class Loop extends Statement

  final case class WhileLoop(cond: Expr, body: Statement) extends Loop {
    override def children: List[Ast] = List(cond, body)
  }

  final case class CStyleForLoop(
                                  initStats: List[LocalDef],
                                  cond: Expr,
                                  stepStats: List[Assignment],
                                  body: Block
                                ) extends Loop {
    override def children: List[Ast] = initStats ++ List(cond) ++ stepStats :+ body
  }

  final case class ForeachLoop(elemVar: VariableRef, iterated: Expr, body: Block) extends Loop {
    override def children: List[Ast] = List(elemVar, iterated, body)
  }

  final case class TryWith(
                            capabilityId: FunOrVarId,
                            body: Sequence,
                            effectType: TypeIdentifier,
                            typeArgs: List[TypeTree],
                            args: List[FunOrVarId],
                            handler: Sequence
                          ) extends Expr {
    override def children: List[Ast] = (body :: typeArgs) :+ handler
  }

  final case class ResumeExpr(optVal: Option[Expr]) extends Expr {
    override def children: List[Ast] = optVal.toList
  }

  final case class ReturnExpr(optVal: Option[Expr]) extends Expr {
    override def children: List[Ast] = optVal.toList
  }

  /**
   * Cast, e.g. `x as Int`
   */
  final case class Cast(expr: Expr, tpe: TypeTree) extends Expr {
    override def children: List[Ast] = List(expr, tpe)
  }

  final case class HybridCast(expr: Expr) extends Expr {
    override def children: List[Ast] = List(expr)
  }

  /**
   * Type test, e.g. `x is Foo`
   */
  final case class TypeTest(expr: Expr, tpe: TypeTree) extends Expr {
    override def children: List[Ast] = List(expr, tpe)
  }

  final case class PanicExpr(msg: Expr) extends Expr {
    override def children: List[Ast] = List(msg)
  }

  sealed trait TypeTree extends Ast

  final case class RefinedTypeTree(baseTypeTree: TypeTree, predicateTree: Expr) extends TypeTree {
    override def children: List[Ast] = List(baseTypeTree, predicateTree)
  }

  final case class IntRangeTypeTree(lowerBoundOpt: Option[Expr], upperBoundOpt: Option[Expr], upperIncluded: Boolean) extends TypeTree {
    override def children: List[Ast] = lowerBoundOpt.toList ++ upperBoundOpt
  }

  final case class SetTypeTree(elems: List[Expr]) extends TypeTree {
    override def children: List[Ast] = elems
  }

  final case class NegativeSetTypeTree(baseTypeTree: TypeTree, excludedElems: List[Expr]) extends TypeTree {
    override def children: List[Ast] = baseTypeTree :: excludedElems
  }

  final case class NullableTypeTree(wrappedType: TypeTree) extends TypeTree {
    override def children: List[Ast] = List(wrappedType)
  }

  final case class UnionTypeTree(types: List[TypeTree]) extends TypeTree {
    override def children: List[Ast] = types
  }

  final case class IntersectionTypeTree(types: List[TypeTree]) extends TypeTree {
    override def children: List[Ast] = types
  }

  final case class TernaryTypeTree(cond: Expr, leftType: TypeTree, rightType: TypeTree) extends TypeTree {
    override def children: List[Ast] = List(cond, leftType, rightType)
  }

  sealed trait NominalTypeTree extends TypeTree

  final case class PrimitiveTypeTree(primitiveType: PrimitiveType) extends NominalTypeTree {
    override def children: List[Ast] = Nil
  }

  final case class NamedTypeTree(name: TypeIdentifier, typeArgs: List[TypeTree], args: List[Expr]) extends NominalTypeTree {
    override def children: List[Ast] = typeArgs ++ args
  }

  final case class ClosureTypeTree(paramTypes: List[TypeTree], resultType: TypeTree, enforcedPure: Boolean) extends TypeTree {
    override def children: List[Ast] = paramTypes :+ resultType
  }
  
  final case class CapabilityTypeTree(effectId: TypeIdentifier, typeArgs: List[TypeTree]) extends TypeTree {
    override def children: List[Ast] = typeArgs
  }

}
