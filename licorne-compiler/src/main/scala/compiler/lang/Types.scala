package compiler.lang

import compiler.identifiers.{Identifier, ItId, TypeIdentifier}
import compiler.irs.ircorne.Formulas.*
import compiler.irs.ircorne.IRcorne.Scope
import compiler.lang.Types.PrimitiveType.*
import compiler.reasoning.{Solver, TypeSimplifier}
import compiler.reporting.Position
import compiler.stdlib.StdLib
import compiler.typing.contexts.{DealiasingContext, ResolutionContext, SubtypingContext, TypeParamsContext}
import compiler.util.SeqSet
import compiler.valproxies.ProxyStore
import compiler.valuesconversion.GlobalValuesContext

import java.util.concurrent.atomic.AtomicLong
import scala.collection
import scala.collection.mutable
import scala.util.boundary


object Types {

  sealed trait Type {
    def formulaDependencies: List[Formula]

    def baseTypeAssumingNoAlias: Type

    def baseType(using dealiasingCtx: DealiasingContext): Type =
      dealiasingCtx.dealiasType(this).baseTypeAssumingNoAlias

    def children: List[Type]

    def traversePreOrder(action: Type => Unit): Unit = {
      action(this)
      for (child <- children) {
        child.traversePreOrder(action)
      }
    }
    
    def traversePreOrderPartial(action: Type => Boolean): Unit = {
      val continue = action(this)
      if (continue) {
        for (child <- children) {
          child.traversePreOrderPartial(action)
        }
      }
    }
  }

  sealed trait NominalType extends Type

  enum PrimitiveType(val str: String) extends NominalType {
    case IntType extends PrimitiveType("Int")
    case DoubleType extends PrimitiveType("Double")
    case BooleanType extends PrimitiveType("Boolean")

    case NullType extends PrimitiveType("Null")
    case AnyType extends PrimitiveType("Any")
    case UnitType extends PrimitiveType("Unit")
    case NothingType extends PrimitiveType("Nothing")

    override def formulaDependencies: List[Formula] = List.empty

    override def baseTypeAssumingNoAlias: Type = this

    override def children: List[Type] = List.empty

    override def toString: String = str
  }

  def primTypeFor(name: TypeIdentifier): Option[PrimitiveType] = {
    PrimitiveType.values.find(_.str == name.stringId)
  }

  final case class NamedType(typeName: TypeIdentifier, typeArgs: List[Type], args: List[Formula]) extends NominalType {

    def isSimpleName: Boolean = typeArgs.isEmpty && args.isEmpty

    override def formulaDependencies: List[Formula] = typeArgs.flatMap(_.formulaDependencies) ++ args

    override def baseTypeAssumingNoAlias: Type = this

    override def children: List[Type] = typeArgs

    override def toString: String = {
      val typeParamsDescr = if typeArgs.isEmpty then "" else typeArgs.mkString("[", ",", "]")
      val paramsDescr = if args.isEmpty then "" else args.mkString("(", ",", ")")
      typeName.toString + typeParamsDescr + paramsDescr
    }
  }

  final case class ClosureType(params: List[Type], result: Type, enforcedPure: Boolean) extends Type {
    override def formulaDependencies: List[Formula] = params.flatMap(_.formulaDependencies) ++ result.formulaDependencies

    override def baseTypeAssumingNoAlias: Type = this

    override def children: List[Type] = params :+ result

    override def toString: String =
      (if enforcedPure then s"${Keyword.Pure} " else "") ++ s"(${params.mkString(",")}) -> $result"
  }

  final case class UnionType private(types: SeqSet[Type]) extends Type {
    override def formulaDependencies: List[Formula] = types.flatMap(_.formulaDependencies).toList

    override def baseTypeAssumingNoAlias: Type = UnionType(types.map(_.baseTypeAssumingNoAlias))

    override def children: List[Type] = types.toList

    override def toString: String = types.mkString(" | ")
  }

  object UnionType {

    def apply(types: SeqSet[Type]): Type = {
      val flattenedTypes = types.flatMap {
        case UnionType(types) => types
        case tpe => List(tpe)
      }
      flattenedTypes.size match {
        case 0 => NothingType
        case 1 => flattenedTypes.head
        case _ => new UnionType(flattenedTypes)
      }
    }

    def apply(types: Iterable[Type]): Type =
      apply(SeqSet(types))

    def apply(types: Type*): Type =
      apply(SeqSet(types))
  }

  final case class IntersectionType private(types: SeqSet[Type]) extends Type {
    override def formulaDependencies: List[Formula] = types.flatMap(_.formulaDependencies).toList

    override def baseTypeAssumingNoAlias: Type = IntersectionType(types.map(_.baseTypeAssumingNoAlias))

    override def children: List[Type] = types.toList

    override def toString: String = types.mkString(" & ")
  }

  object IntersectionType {

    def apply(types: SeqSet[Type]): Type = {
      val flattenedTypes = types.flatMap {
        case IntersectionType(types) => types
        case tpe => List(tpe)
      }
      flattenedTypes.size match {
        case 0 => AnyType
        case 1 => flattenedTypes.head
        case _ => new IntersectionType(flattenedTypes)
      }
    }

    def apply(types: Iterable[Type]): Type =
      apply(SeqSet(types))

    def apply(types: Type*): Type =
      apply(SeqSet(types))
  }

  final case class TernaryType(cond: Formula, left: Type, right: Type) extends Type {

    def toUnion: Type = UnionType(left, right)

    override def formulaDependencies: List[Formula] = cond +: (left.formulaDependencies ++ right.formulaDependencies)

    override def baseTypeAssumingNoAlias: Type = TernaryType(cond, left.baseTypeAssumingNoAlias, right.baseTypeAssumingNoAlias)

    override def children: List[Type] = List(left, right)

    override def toString: String = s"${Keyword.If} ($cond) $left ${Keyword.Else} $right"
  }

  final case class RefinedType(baseType: Type, predicate: Formula) extends Type {
    override def formulaDependencies: List[Formula] = baseType.formulaDependencies :+ predicate

    override def baseTypeAssumingNoAlias: Type = baseType.baseTypeAssumingNoAlias

    override def children: List[Type] = List(baseType)

    def flattenedRefinement(using globalValsCtx: GlobalValuesContext): RefinedType = {

      def flattenPred(refinedType: RefinedType): (Type, Formula) = {
        val RefinedType(baseType, predicate) = refinedType
        baseType match {
          case inner@RefinedType(innerBase, innerPredicate) =>
            val (base, prevPred) = flattenPred(inner)
            val mergedPred = LogicalAnd(prevPred, predicate)
            (base, mergedPred)
          case range: IntRangeType =>
            range.boundsAsPredicate(globalValsCtx.itValue) match {
              case BoolConst(true) => (range.baseType, predicate)
              case boundsPred => (range.baseType, LogicalAnd(boundsPred, predicate))
            }
          case _ => (baseType, predicate)
        }
      }

      val (base, pred) = flattenPred(this)
      RefinedType(base, pred)
    }

    def predicateAsSetOfConjuncts: SeqSet[Formula] = SeqSet(predicate.splitConjuncts)
    
    def asSetType: Option[Iterable[ConstFormula]] = boundary {
      Some(predicate.splitDisjuncts.map {
        case Equality(UninterpretedConstIdValue(ItId.stringId, _, _, _), cst: ConstFormula) => cst
        case Equality(cst: ConstFormula, UninterpretedConstIdValue(ItId.stringId, _, _, _)) => cst
        case _ => boundary.break(None)
      })
    }
    
    def asNegSetType: Option[Iterable[Formula]] = boundary {
      Some(predicate.splitConjuncts.map {
        case LogicalNot(Equality(UninterpretedConstIdValue(ItId.stringId, _, _, _), rhs)) => rhs
        case LogicalNot(Equality(lhs, UninterpretedConstIdValue(ItId.stringId, _, _, _))) => lhs
        case _ => boundary.break(None)
      })
    }

    override def toString: String =
      asSetType match {
        case Some(constants) => constants.mkString("{", ",", "}")
        case None => asNegSetType match {
          case Some(excluded) => s"$baseType\\${excluded.mkString("{", ",", "}")}"
          case None => s"$baseType ${Keyword.With} $predicate"
        }
      }
  }

  object RefinedType {

    def ofSet(elems: Iterable[ConstFormula])(using globalValsCtx: GlobalValuesContext): Type = {
      val itVal = globalValsCtx.itValue
      elems match {
        case Nil => NothingType
        case firstElem :: _ =>
          val baseType = baseTypeOfLiteral(firstElem)
          val pred = elems.map(Equality(itVal, _)).reduceLeft[Formula](LogicalOr(_, _))
          RefinedType(baseType, pred)
      }
    }
    
    def ofNegativeSet(baseType: Type, excludedElems: Iterable[Formula])(using globalValsCtx: GlobalValuesContext): Type = {
      val itVal = globalValsCtx.itValue
      excludedElems match {
        case Nil => baseType
        case excludedElems =>
          val pred = excludedElems.map(excluded => LogicalNot(Equality(itVal, excluded))).reduceLeft[Formula](LogicalAnd(_, _))
          RefinedType(baseType, pred).flattenedRefinement
      }
    }

  }

  final case class IntRangeType(lowerBoundOpt: Option[Formula], upperBoundOpt: Option[Formula]) extends Type {
    override def formulaDependencies: List[Formula] = lowerBoundOpt.toList ++ upperBoundOpt
    
    def isCharRange: Boolean = lowerBoundOpt.exists(_.isInstanceOf[CharConst]) || upperBoundOpt.exists(_.isInstanceOf[CharConst])
    
    def baseType: Type = if isCharRange then StdLib.charType else IntType

    override def baseTypeAssumingNoAlias: Type = baseType

    override def children: List[Type] = List.empty

    def isMereInt: Boolean = lowerBoundOpt.isEmpty && upperBoundOpt.isEmpty

    def boundsAsPredicate(itValue: IdValue): Formula = (lowerBoundOpt, upperBoundOpt) match {
      case (Some(lb), Some(ub)) => LogicalAnd(LessOrEq(lb, itValue), LessOrEq(itValue, ub))
      case (Some(lb), None) => LessOrEq(lb, itValue)
      case (None, Some(ub)) => LessOrEq(itValue, ub)
      case (None, None) => BoolConst(true)
    }

    override def toString: String = {
      val lbDescrOpt = lowerBoundOpt.map(_.toString)
      val ((ubDescrOpt, isUbExcl), ubIsAtomic) = upperBoundOpt match {
        case Some(Plus(end, Neg(IntConst(1)))) => Some(end.toString) -> true -> end.isAtomic
        case Some(Plus(end, IntConst(-1))) => Some(end.toString) -> true -> end.isAtomic
        case upperBoundOpt => upperBoundOpt.map(_.toString) -> false -> upperBoundOpt.forall(_.isAtomic)
      }
      val useSpaces = lowerBoundOpt.exists(!_.isAtomic) || !ubIsAtomic
      val sb = StringBuilder()
      sb.append("[")
      lbDescrOpt.foreach(sb.append)
      if (useSpaces) {
        sb.append(" ")
      }
      sb.append(Operator.DotDot.str)
      if (isUbExcl) {
        sb.append(Operator.LessThan.str)
      }
      if (useSpaces) {
        sb.append(" ")
      }
      ubDescrOpt.foreach(sb.append)
      sb.append("]")
      sb.toString()
    }
  }

  object IntRangeType {

    def singleton(elem: Formula): IntRangeType =
      IntRangeType(Some(elem), Some(elem))

    def singletonInt(elem: Int): IntRangeType =
      singleton(IntConst(elem))
      
    def singletonChar(elem: Char): IntRangeType =
      singleton(CharConst(elem))

    def ofLowerBound(lb: Formula): IntRangeType =
      IntRangeType(Some(lb), None)

    def ofUpperBound(ub: Formula): IntRangeType =
      IntRangeType(None, Some(ub))

    def apply(from: Formula, to: Formula): IntRangeType =
      IntRangeType(Some(from), Some(to))

    def apply(from: Int, to: Formula): IntRangeType =
      IntRangeType(IntConst(from), to)

    def apply(from: Formula, to: Int): IntRangeType =
      IntRangeType(from, IntConst(to))

    def apply(from: Int, to: Int): IntRangeType =
      IntRangeType(IntConst(from), IntConst(to))

    val strictlyPositive: IntRangeType = ofLowerBound(IntConst(1))
    val nonNegative: IntRangeType = ofLowerBound(IntConst(0))
    val nonPositive: IntRangeType = ofUpperBound(IntConst(0))
    val strictlyNegative: IntRangeType = ofUpperBound(IntConst(-1))

  }

  /**
   * @param nullatedType the type wrapped by this NullableType
   *                     (name is intentionally confusing to discourage premature assumptions on its meaning)
   */
  final case class NullableType private(nullatedType: Type) extends Type {
    override def formulaDependencies: List[Formula] = nullatedType.formulaDependencies

    override def baseTypeAssumingNoAlias: Type = NullableType(nullatedType.baseTypeAssumingNoAlias)

    override def children: List[Type] = List(nullatedType)

    override def toString: String = nullatedType match {
      case nullatedType: (ClosureType | RefinedType | UnionType | IntersectionType | TernaryType) => s"($nullatedType)?"
      case nullatedType => s"$nullatedType?"
    }
  }

  object NullableType {
    def apply(nullatedType: Type): NullableType = nullatedType match {
      case nullableType: NullableType => nullableType
      case nonNullType => new NullableType(nonNullType)
    }
  }
  
  final case class CapabilityType(effectType: Type) extends Type {
    override def formulaDependencies: List[Formula] = effectType.formulaDependencies

    override def baseTypeAssumingNoAlias: Type = this

    override def children: List[Type] = List(effectType)

    override def toString: String = s"#$effectType"
  }

  private val typeVarUidGen = new AtomicLong(-1)

  final class TypeVariable private(
                                    val id: Identifier,
                                    val upperBoundOpt: Option[Type],
                                    val lowerBoundOpt: Option[Type],
                                    val typeParamsCtx: TypeParamsContext,
                                    val instantiationPosOpt: Option[Position],
                                    ignoreRefinementOnResolve: Boolean
                                  ) extends Type {
    private val uid = typeVarUidGen.incrementAndGet()
    private var actualTypeOptBackingField = Option.empty[Type]
    private var lockedFlag = false
    private var resolCandidateOpt = Option.empty[Type]

    private def actualTypeOptAccessor: Option[Type] = actualTypeOptBackingField match {
      case Some(tpe) =>
        lock()
        Some(tpe)
      case None => None
    }

    private def setActualType(tpe: Type): Unit = {
      actualTypeOptBackingField = Some(tpe match {
        case NamedType(StdLib.stringLTypeId, Nil, List(_)) => StdLib.stringType
        case rng@IntRangeType(Some(lb), Some(ub)) if lb == ub => rng.baseType
        case tpe => tpe
      })
    }

    override def formulaDependencies: List[Formula] = List.empty

    override def baseTypeAssumingNoAlias: Type = this

    override def children: List[Type] = List.empty

    def resolve(tpe: Type)(using DealiasingContext): Unit = {
      resolveNoDealias(maybeKeepOnlyBase(tpe))
    }

    private def resolveNoDealias(tpe: Type): Unit = {
      if (isResolved) {
        throw IllegalStateException("type variable was already resolved")
      }
      val actualTpe = goUpPath(tpe)
      if (actualTpe != this) {
        setActualType(actualTpe)
      }
    }

    def remapIfNotLocked(tpe: Type)(using DealiasingContext): Unit = {
      if (!isResolved) {
        throw IllegalStateException("cannot remap an unresolved type variable")
      }
      if (!lockedFlag) {
        val actualTpe = goUpPath(maybeKeepOnlyBase(tpe))
        if (actualTpe != this) {
          setActualType(actualTpe)
        }
      }
    }

    def lock(): Unit = {
      lockedFlag = true
    }

    def actualTypeIfResolved: Option[Type] = actualTypeOptAccessor.map(goUpPath)

    def isResolved: Boolean = actualTypeIfResolved.isDefined

    def substitutedIfResolved: Type = actualTypeIfResolved.getOrElse(this)

    def setResolutionCandidate(candidate: Type): Unit = {
      resolCandidateOpt = Some(candidate)
    }

    def promoteAnyResolutionCandidate(): Unit = {
      if (!isResolved && !lockedFlag) {
        resolCandidateOpt.foreach(resolveNoDealias)
      }
    }

    override def toString: String =
      if isResolved then actualTypeIfResolved.get.toString else s"?$id"

    private def maybeKeepOnlyBase(tpe: Type)(using dealiasingCtx: DealiasingContext): Type =
      if ignoreRefinementOnResolve then tpe.baseType else tpe

    private def goUpPath(tpe: Type): Type = tpe match {
      case tVar: TypeVariable => tVar.actualTypeOptAccessor match {
        case Some(actualType) =>
          val repr = goUpPath(actualType)
          tVar.setActualType(repr)
          repr
        case None => tpe
      }
      case _ => tpe
    }
  }

  object TypeVariable {
    def apply(id: Identifier, upperBoundOpt: Option[Type], lowerBoundOpt: Option[Type], typeParamsCtx: TypeParamsContext, instantiationPosOpt: Option[Position], ignoreRefinementOnResolve: Boolean = false)(tvRegistrator: TypeVariable => Unit): TypeVariable = {
      val tv = new TypeVariable(id, upperBoundOpt, lowerBoundOpt, typeParamsCtx, instantiationPosOpt, ignoreRefinementOnResolve)
      tvRegistrator(tv)
      tv
    }
  }

  def isExtreme(tpe: Type): Boolean = tpe match {
    case NothingType | UnitType | AnyType | NullableType(AnyType) | NullType => true
    case _ => false
  }

  def baseTypeOfLiteral(firstElem: ConstFormula): Type = {
    firstElem match {
      case IntConst(value) => IntType
      case DoubleConst(value) => DoubleType
      case BoolConst(value) => BooleanType
      case CharConst(value) => StdLib.charType
      case StringConst(value) => StdLib.stringType
    }
  }

  def unifyTypes(candidate: Type, shape: Type)
                (using dealiasingCtx: DealiasingContext, subtypingCtx: SubtypingContext, resolCtx: ResolutionContext): Unit = {
    (dealiasingCtx.dealiasType(candidate).withTypeVarsExpanded, dealiasingCtx.dealiasType(shape).withTypeVarsExpanded) match {
      case (tv: TypeVariable, shape) if !Types.isExtreme(shape) =>
        tv.resolve(shape)
      case (cand, tv: TypeVariable) if !Types.isExtreme(cand) =>
        tv.resolve(cand)
      case (NamedType(candTypeId, candTypeArgs, candArgs), NamedType(shapeTypeId, shapeTypeArgs, shapeArgs)) =>
        for {
          subtypingSubst <- subtypingCtx.subToSuperSubst(shapeTypeId, candTypeId)
          candTSig <- resolCtx.resolveTypeSigAs[RuntimeTypeSignature](candTypeId) // TODO see if this line is really needed: candTSig is unused
          shapeTypeSig <- resolCtx.resolveTypeSigAs[RuntimeTypeSignature](shapeTypeId)
        } {
          val shapeSubst = shapeTypeSig.typeParams.map(_.tid).zip(shapeTypeArgs).toMap
          val composedSubst = subtypingSubst.map {
            case (tParam, tArg@NamedType(tArgId, Nil, Nil)) =>
              tParam -> shapeSubst.getOrElse(tArgId, tArg)
            case (tParam, tArg) =>
              tParam -> tArg
          }
          val upcastShapeType = shapeTypeSig.toType(composedSubst)
          for ((h, s) <- candTypeArgs.zip(upcastShapeType.typeArgs)) {
            unifyTypes(h, s)
          }
        }
      case (ClosureType(candParams, candResult, _), ClosureType(shapeParams, shapeResult, _)) =>
        for ((ht, st) <- candParams.zip(shapeParams)) {
          unifyTypes(ht, st)
        }
        unifyTypes(candResult, shapeResult)
      case (NullableType(nullatedCand), shape) =>
        unifyTypes(nullatedCand, shape)
      case (cand, NullableType(nullatedShape)) =>
        unifyTypes(cand, nullatedShape)
      case (RefinedType(candBase, _), shape) =>
        unifyTypes(candBase, shape)
      case (cand, RefinedType(shapeBase, _)) =>
        unifyTypes(cand, shapeBase)
      case (CapabilityType(candEffect), CapabilityType(shapeEffect)) =>
        unifyTypes(candEffect, shapeEffect)
      case _ => ()
      // TODO also handle IntersectionTypes / UnionTypes / TernaryTypes?
    }
  }

  extension (tpe: Type) def applyRecursivelyToTypes(tpf: PartialFunction[Type, Type]): Type =
    tpe.applyRecursively(tpf.applyOrElse(_, identity), identity)

  extension (tpe: Type) def applyToFormulas(fpf: PartialFunction[Formula, Formula]): Type =
    tpe.applyRecursively(identity, fpf.applyOrElse(_, identity))

  extension (tpe: Type) def applyToFormulas(f: Formula => Formula): Type =
    tpe.applyRecursively(identity, f)

  extension (tpe: Type) def applyRecursively(tf: Type => Type, ff: Formula => Formula): Type = tf(tpe match {
    case primitiveType: PrimitiveType => primitiveType
    case NamedType(typeName, typeArgs, args) =>
      NamedType(typeName, typeArgs.map(_.applyRecursively(tf, ff)), args.map(ff))
    case ClosureType(params, result, enforcedPure) =>
      ClosureType(params.map(_.applyRecursively(tf, ff)), result.applyRecursively(tf, ff), enforcedPure)
    case UnionType(types) => UnionType(types.map(_.applyRecursively(tf, ff)))
    case IntersectionType(types) => IntersectionType(types.map(_.applyRecursively(tf, ff)))
    case TernaryType(cond, left, right) => TernaryType(ff(cond), left.applyRecursively(tf, ff), right.applyRecursively(tf, ff))
    case RefinedType(baseType, predicate) => RefinedType(baseType.applyRecursively(tf, ff), ff(predicate))
    case IntRangeType(lowerBoundOpt, upperBoundOpt) => IntRangeType(lowerBoundOpt.map(ff), upperBoundOpt.map(ff))
    case NullableType(nullatedType) => NullableType(nullatedType.applyRecursively(tf, ff))
    case CapabilityType(effectType) => CapabilityType(effectType.applyRecursively(tf, ff))
    case tv: TypeVariable => tv
  })

  extension (tpe: Type) def substitute(typesSubst: collection.Map[TypeIdentifier, Type], valsSubst: collection.Map[IdValue, Formula], substituteResolutionTargets: Boolean = false): Type = {
    val typesSubstPF: PartialFunction[Type, Type] = {
      case NamedType(typeName, Nil, Nil) if typesSubst.contains(typeName) =>
        typesSubst.apply(typeName).substitute(Map.empty, valsSubst, substituteResolutionTargets)
    }
    tpe.applyRecursively(typesSubstPF.applyOrElse(_, identity), _.substitute(valsSubst, substituteResolutionTargets))
  }

  extension (tpe: Type) def withTypeVarsExpanded: Type =
    tpe.applyRecursivelyToTypes {
      case tv: TypeVariable => tv.substitutedIfResolved
    }

  extension (tpe: Type) def filtered(assignmentTarget: Formula, currScopeAndProxyStoreOpt: Option[(Scope, ProxyStore)])
                                    (using globalValsCtx: GlobalValuesContext, resolutionCtx: ResolutionContext, typeSimplifier: TypeSimplifier, typeParamsCtx: TypeParamsContext): Type =
    tpe.applyRecursivelyToTypes {
      case RefinedType(baseType, predicate) =>

        def filterPred(predicate: Formula): List[Formula] = predicate match {
          case LogicalAnd(lhs, rhs) =>
            filterPred(lhs) ++ filterPred(rhs)
          case predicate if assignmentTarget.typeCanMention(predicate) => List(predicate)
          case _ => List.empty
        }

        filterPred(predicate) match {
          case Nil => baseType
          case conjuncts =>
            val newScopeRoot = assignmentTarget.idValsDependencies.map(_.definingScope).maxByOption(_.depth).getOrElse(globalValsCtx.globalScope)
            val newScope = Scope.nestedInsideNodeOpt(newScopeRoot, None)
            val newItVal = newScope.newParam(ItId, currScopeAndProxyStoreOpt.flatMap(_._1.getPosition))
            conjuncts.reduce(LogicalAnd(_, _)).filteredAsCondition(assignmentTarget) match {
              case Some(newPredicate) => RefinedType(baseType.filtered(assignmentTarget, currScopeAndProxyStoreOpt), newPredicate)
              case None => baseType
            }
        }
      case IntRangeType(lowerBoundOpt, upperBoundOpt) =>
        val newLb = expandBound(lowerBoundOpt, assignmentTarget, _.lowerBoundOpt, currScopeAndProxyStoreOpt)
        val newUb = expandBound(upperBoundOpt, assignmentTarget, _.upperBoundOpt, currScopeAndProxyStoreOpt)
        IntRangeType(newLb, newUb)
    }

  extension (tpe: Type) def filtered(assignmentTargetOpt: Option[Formula], currScopeAndProxyStoreOpt: Option[(Scope, ProxyStore)])
                                    (using resolutionCtx: ResolutionContext, typeSimplifier: TypeSimplifier, typeParamsCtx: TypeParamsContext, globalValsCtx: GlobalValuesContext): Type =
    assignmentTargetOpt match {
      case Some(assignmentTarget) =>
        tpe.filtered(assignmentTarget, currScopeAndProxyStoreOpt)
      case None => tpe
    }

  extension (formula: Formula) def filteredAsCondition(assignmentTarget: Formula): Option[Formula] = formula match {
    case LogicalAnd(lhs, rhs) =>
      (lhs.filteredAsCondition(assignmentTarget), rhs.filteredAsCondition(assignmentTarget)) match {
        case (Some(l), Some(r)) => Some(LogicalAnd(l, r))
        case (someL@Some(_), None) => someL
        case (None, someR@Some(_)) => someR
        case (None, None) => None
      }
    case formula => Option.when(assignmentTarget.typeCanMention(formula))(formula)
  }

  extension (tpe: Type) def ignoreNullabilityShallow(using GlobalValuesContext): Type = tpe match {
    case NullableType(nullatedType) => nullatedType
    case refinedType: RefinedType =>
      val RefinedType(base, pred) = refinedType.flattenedRefinement
      RefinedType(base.ignoreNullabilityShallow, pred)
    case tpe => tpe
  }

  extension (tpe: Type) def asRefinedType(using globalValsCtx: GlobalValuesContext): RefinedType = {
    import globalValsCtx.itValue
    tpe match {
      case refinedType: RefinedType => refinedType
      case IntRangeType(lowerBoundOpt, upperBoundOpt) if lowerBoundOpt == upperBoundOpt =>
        RefinedType(IntType, lowerBoundOpt match {
          case Some(lb) => Equality(itValue, lb)
          case None => BoolConst(true)
        })
      case IntRangeType(lowerBoundOpt, upperBoundOpt) =>
        val predicateParts = lowerBoundOpt.map(LessOrEq(_, itValue)) ++ upperBoundOpt.map(LessOrEq(itValue, _))
        val predicate = if predicateParts.isEmpty then BoolConst(true) else predicateParts.reduce[Formula](LogicalAnd(_, _))
        RefinedType(IntType, predicate)
      case IntersectionType(types) =>
        val refTypes = types.map(_.asRefinedType)
        val bases = refTypes.map(_.baseType)
        val predicates = refTypes.flatMap(_.predicateAsSetOfConjuncts)
        val pred = if predicates.isEmpty then BoolConst(true) else predicates.reduceLeft(LogicalAnd(_, _))
        RefinedType(IntersectionType(bases), pred)
      case tpe => RefinedType(tpe, BoolConst(true))
    }
  }

  extension (tpe: Type) def withTypeVarsSubstituted: Option[Type] = {

    def substAll(ls: Iterable[Type]): Option[List[Type]] = boundary {
      val resB = List.newBuilder[Type]
      for (t <- ls) {
        t.withTypeVarsSubstituted match {
          case Some(t) =>
            resB.addOne(t)
          case None =>
            boundary.break(None)
        }
      }
      Some(resB.result())
    }

    tpe match {
      case primitiveType: PrimitiveType => Some(primitiveType)
      case NamedType(typeName, typeArgs, args) =>
        for {
          typeArgs <- substAll(typeArgs)
        } yield NamedType(typeName, typeArgs, args)
      case ClosureType(params, result, enforcedPure) =>
        for {
          params <- substAll(params)
          result <- result.withTypeVarsSubstituted
        } yield ClosureType(params, result, enforcedPure)
      case UnionType(types) =>
        for {
          types <- substAll(types)
        } yield UnionType(types)
      case IntersectionType(types) =>
        for {
          types <- substAll(types)
        } yield IntersectionType(types)
      case TernaryType(cond, left, right) =>
        for {
          left <- left.withTypeVarsSubstituted
          right <- right.withTypeVarsSubstituted
        } yield TernaryType(cond, left, right)
      case RefinedType(baseType, predicate) =>
        for {
          baseType <- baseType.withTypeVarsSubstituted
        } yield RefinedType(baseType, predicate)
      case rangeType: IntRangeType => Some(rangeType)
      case NullableType(nullatedType) =>
        for {
          nullatedType <- nullatedType.withTypeVarsSubstituted
        } yield NullableType(nullatedType)
      case CapabilityType(effectType) =>
        for {
          effectType <- effectType.withTypeVarsSubstituted
        } yield CapabilityType(effectType)
      case tv: TypeVariable => tv.actualTypeIfResolved
    }
  }

  extension (tpe: Type) def allTypeVariables: SeqSet[TypeVariable] = {
    val typeVars = mutable.LinkedHashSet.empty[TypeVariable]
    tpe.traversePreOrder {
      case tv: TypeVariable if tv.isResolved =>
        typeVars.addAll(tv.withTypeVarsExpanded.allTypeVariables)
      case tv: TypeVariable =>
        typeVars.add(tv)
      case _ => ()
    }
    SeqSet(typeVars)
  }

  extension (tpe: Type) def withDependenciesTransformed(f: Formula => Formula): Type = {
    val typesPF: PartialFunction[Type, Type] = {
      case tv: TypeVariable => tv.actualTypeIfResolved match {
        case Some(actualType) => actualType.withDependenciesTransformed(f)
        case None => tv
      }
    }
    tpe.applyRecursively(typesPF.applyOrElse(_, identity), f)
  }

  extension (tpe: Type) def mentionsType(target: Type): Boolean = boundary {
    tpe.traversePreOrder {
      case `target` => boundary.break(true)
      case _ => ()
    }
    false
  }

  extension (tpe: Type) def breakdownIfIntersection: SeqSet[Type] = tpe match {
    case IntersectionType(types) => types
    case tpe => SeqSet(tpe)
  }

  extension (tpe: Type) def flattenedPredIfGenRefined(using GlobalValuesContext): Type = tpe match {
    case refinedType: RefinedType => refinedType.flattenedRefinement
    case tpe => tpe
  }
  
  extension (tpe: Type) def isProvablyNonNull(using globalValsCtx: GlobalValuesContext, solver: Solver): Boolean = {
    val itVal = globalValsCtx.itValue
    val nullVal = globalValsCtx.nullVal
    tpe match {
      case NullType => false
      case _: PrimitiveType => true
      case NamedType(typeName, typeArgs, args) => true
      case ClosureType(params, result, enforcedPure) => true
      case UnionType(types) => types.forall(_.isProvablyNonNull)
      case IntersectionType(types) => types.exists(_.isProvablyNonNull)
      case TernaryType(cond, left, right) =>
        (solver.canDisprove(cond) || left.isProvablyNonNull) && (solver.canProve(cond) || right.isProvablyNonNull)
      case refType@RefinedType(baseType, predicate) => baseType.isProvablyNonNull || solver.canProveImplication(predicate, LogicalNot(Equality(itVal, nullVal)))
      case IntRangeType(lowerBoundOpt, upperBoundOpt) => true
      case NullableType(nullatedType) => false
      case CapabilityType(effectType) => true
      case tv: TypeVariable if tv.isResolved => tv.withTypeVarsSubstituted.get.isProvablyNonNull
      case tv: TypeVariable => false
    }
  }

  private def expandBound(boundOpt: Option[Formula], assignmentTarget: Formula, expansionFunc: IntRangeType => Option[Formula], currScopeAndProxyStoreOpt: Option[(Scope, ProxyStore)])
                         (using typeSimplifier: TypeSimplifier, typeParamsCtx: TypeParamsContext): Option[Formula] = boundOpt match {
    case None => None
    case sb@Some(bound) if bound.idValsDependencies.forall(assignmentTarget.typeCanMention) => sb
    case Some(bound) =>
      currScopeAndProxyStoreOpt match {
        case Some(currScope, proxyStore) =>
          currScope.getCurrentTypeOf(bound)(using proxyStore) match {
            case range: IntRangeType =>
              expandBound(expansionFunc(range), assignmentTarget, expansionFunc, currScopeAndProxyStoreOpt)
            case _ => None
          }
        case None => None
      }
  }

}
