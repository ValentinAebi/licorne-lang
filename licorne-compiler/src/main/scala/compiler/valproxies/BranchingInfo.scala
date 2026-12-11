package compiler.valproxies

import compiler.identifiers.TypeIdentifier
import compiler.irs.ircorne.Formulas.*
import compiler.lang.Types
import compiler.lang.Types.*
import compiler.lang.Types.PrimitiveType.{AnyType, NothingType}
import compiler.reasoning.{MeetJoinComputer, Solver}
import compiler.typing.contexts.SubtypingContext.DowncastTargetCheckResult.*
import compiler.typing.contexts.{ResolutionContext, SubtypingContext, TypeParamsContext}
import compiler.typing.smartcasting.TypesReasoningCache
import compiler.util.*
import compiler.valproxies.BoundMode.*
import compiler.valproxies.BranchingInfo.SmartcastData
import compiler.valuesconversion.GlobalValuesContext

import scala.collection.SeqMap
import scala.util.boundary

final case class BranchingInfo(
                                smartcasts: SeqMap[Formula, SmartcastData],
                                assumptions: SeqSet[Formula]
                              ) {

  def ++(that: BranchingInfo): BranchingInfo = BranchingInfo(
    this.smartcasts.mergeCombineInOrder(that.smartcasts)(_ ++ _),
    this.assumptions.concat(that.assumptions)
  )

  def boundsFor(subject: IdValue, solver: Solver): (Iterable[Formula], Iterable[Formula]) = {
    import compiler.irs.ircorne.FormulasDsl.*
    val lowerBoundsB = List.newBuilder[Formula]
    val upperBoundsB = List.newBuilder[Formula]
    assumptions.foreach {
      case LessOrEq(`subject`, rhs) =>
        upperBoundsB.addOne(rhs)
      case LessThan(`subject`, rhs) =>
        upperBoundsB.addOne(rhs - 1)
      case LessOrEq(lhs, `subject`) =>
        lowerBoundsB.addOne(lhs)
      case LessThan(lhs, `subject`) =>
        lowerBoundsB.addOne(lhs + 1)
      case _ => ()
    }
    (lowerBoundsB.result(), upperBoundsB.result())
  }

  /**
   * Make sure `x == Obj` and `x is Obj` are treated as equivalent
   */
  def crossObjData(using globalValsCtx: GlobalValuesContext): BranchingInfo = {
    val newAssumptions = for {
      (subject, SmartcastData(knownIs, knownIsNot)) <- smartcasts
      tid <- knownIs
      objVal <- globalValsCtx.resolveObjectIfKnown(tid)
    } yield Equality(subject, objVal)
    val itVal = globalValsCtx.itValue
    val newKnownIs = (assumptions.toList.flatMap {
      case Equality(lhs: IdValue, rhs) =>
        globalValsCtx.getNameOfObject(lhs).map(rhs -> _)
      case _ => None
    } ++ assumptions.toList.flatMap {
      case Equality(lhs, rhs: IdValue) =>
        globalValsCtx.getNameOfObject(rhs).map(lhs -> _)
      case _ => None
    }).valuesGroupedByKey.mapVals(SmartcastData(_, Iterable.empty))
    val newKnownIsNot = (assumptions.toList.flatMap {
      case LogicalNot(Equality(lhs: IdValue, rhs)) =>
        globalValsCtx.getNameOfObject(lhs).map(rhs -> _)
      case _ => None
    } ++ assumptions.toList.flatMap {
      case LogicalNot(Equality(lhs, rhs: IdValue)) =>
        globalValsCtx.getNameOfObject(rhs).map(lhs -> _)
      case _ => None
    }).valuesGroupedByKey.mapVals(SmartcastData(Iterable.empty, _))
    this ++ BranchingInfo(SeqMap.from(newKnownIs), SeqSet.empty) ++ BranchingInfo(SeqMap.from(newKnownIsNot), SeqSet.empty) ++ BranchingInfo(SeqMap.empty, SeqSet(newAssumptions))
  }

}

object BranchingInfo {

  val empty: BranchingInfo = BranchingInfo(SeqMap.empty, SeqSet.empty)

  def ofPositiveSmartcast(subject: Formula, tpe: TypeIdentifier): BranchingInfo =
    BranchingInfo(SeqMap(subject -> SmartcastData(SeqSet(tpe), SeqSet.empty)), SeqSet.empty)

  def ofNegativeSmartcast(subject: Formula, tpe: TypeIdentifier): BranchingInfo =
    BranchingInfo(SeqMap(subject -> SmartcastData(SeqSet.empty, SeqSet(tpe))), SeqSet.empty)

  def ofAssumption(assumption: Formula): BranchingInfo =
    BranchingInfo(SeqMap.empty, SeqSet(assumption))
    
  def ofAssumptions(assumptions: Iterable[Formula]): BranchingInfo =
    BranchingInfo(SeqMap.empty, SeqSet(assumptions))

  final case class SmartcastData(knownIs: SeqSet[TypeIdentifier], knownIsNot: SeqSet[TypeIdentifier]) {

    def ++(that: SmartcastData): SmartcastData = SmartcastData(
      this.knownIs.concat(that.knownIs),
      this.knownIsNot.concat(that.knownIsNot)
    )

    def tryToSmartcast(originalType: Type, typesReasoningCache: TypesReasoningCache)
                      (using tpCtx: TypeParamsContext, subtypingCtx: SubtypingContext, resolCtx: ResolutionContext, meetJoin: MeetJoinComputer): Option[Type] = {

      def tryToSmartcastByExclusion(tids: List[TypeIdentifier]): Option[Type] = boundary {
        val candidates =
          tids.flatMap { tid =>
            typesReasoningCache.developUnencapsulated(tid) match {
              case Some(dataclasses) => dataclasses.map(_.id)
              case None => List(tid)
            }
          }.filterNot(tid => knownIsNot.exists(forbiddenSuper => subtypingCtx.subToSuperSubst(tid, forbiddenSuper).isDefined))
        candidates match {
          case Nil => Some(NothingType)
          case List(candidate) =>
            subtypingCtx.checkDowncastTarget(originalType, candidate, acceptTypeParamTarget = true).asOption.filter(_ != originalType)
          case _ => None
        }
      }

      def tryToSmartcastByInclusion: Option[Type] = boundary {
        for (tpe <- knownIs.reverse) {
          subtypingCtx.checkDowncastTarget(originalType, tpe, acceptTypeParamTarget = true) match {
            case CanDowncast(tpe) => boundary.break(Some(tpe))
            case CannotDowncast(reason) => ()
          }
        }
        None
      }

      def tryToSmartcast(tids: List[TypeIdentifier]): Option[Type] =
        tryToSmartcastByExclusion(tids).orElse(tryToSmartcastByInclusion)

      def tryToSmartcastMultiple(types: Iterable[Type]) =
        types.asIterableOfType[NamedType]
          .flatMap(namedTypes => tryToSmartcast(namedTypes.map(_.typeName).toList))

      originalType match {
        case AnyType => tryToSmartcastByInclusion
        case NamedType(typeName, typeArgs, Nil) => tryToSmartcast(List(typeName))
        case NullableType(nullatedType) => this.tryToSmartcast(nullatedType, typesReasoningCache)
        case UnionType(types) => tryToSmartcastMultiple(types)
        case TernaryType(cond, left, right) => tryToSmartcastMultiple(List(left, right))
        case _ => None
      }
    }

  }
  
  object SmartcastData {
    def apply(knownIs: Iterable[TypeIdentifier], knownIsNot: Iterable[TypeIdentifier]): SmartcastData =
      SmartcastData(SeqSet(knownIs), SeqSet(knownIsNot))
  }

}
