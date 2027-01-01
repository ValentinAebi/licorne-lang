package compiler.reasoning

import compiler.identifiers.TypeIdentifier
import compiler.irs.ircorne.{Formulas, InvocationTarget}
import compiler.irs.ircorne.Formulas.*
import compiler.lang.Types.*
import compiler.lang.Types.PrimitiveType.{AnyType, IntType, NothingType, NullType}
import compiler.lang.Variance.*
import compiler.lang.{RuntimeTypeSignature, Types}
import compiler.reasoning.{Solver, TypeSimplifier}
import compiler.stdlib.StdLib
import compiler.typing.contexts.SubtypingContext.SubtypeCheckingMode
import compiler.typing.contexts.SubtypingContext.SubtypeCheckingMode.CheckOnly
import compiler.typing.contexts.{DealiasingContext, ResolutionContext, SubtypingContext, TypeParamsContext}
import compiler.util.{SeqSet, asIterableOfType}
import compiler.valproxies.ProxyStore
import compiler.valuesconversion.GlobalValuesContext

import scala.collection.mutable
import scala.util.boundary

// TODO caching
// TODO check edge cases in join and meet computation (e.g. all types are Null/Nothing/Any)
final class MeetJoinComputer(
                              dealiasingCtx: DealiasingContext,
                              resolutionCtx: ResolutionContext,
                              subtypingCtx: SubtypingContext,
                              solver: Solver,
                              proxyStore: ProxyStore,
                              globalValuesContext: GlobalValuesContext
                            ) {

  private[reasoning] val simplifier = TypeSimplifier(subtypingCtx, solver, dealiasingCtx, this, globalValuesContext)

  private given GlobalValuesContext = globalValuesContext

  private given ResolutionContext = resolutionCtx
  
  private given SubtypeCheckingMode = CheckOnly

  def computeJoinUsingVals(typedVals: (IdValue, Type)*)(using TypeParamsContext): Type =
    computeJoinUsingVals(Iterable.from(typedVals))

  def computeJoinUsingVals(typedVals: Iterable[(IdValue, Type)])(using TypeParamsContext): Type = {
    val itValue = globalValuesContext.itValue
    val expandedTypes = typedVals.map { (idValRaw, tpe) =>
      val idValDev = proxyStore.developNearest(idValRaw)
      val RefinedType(baseType, originalPredicate) = dealiasingCtx.dealiasType(tpe.withTypeVarsExpanded).withTypeVarsExpanded.asRefinedType
      baseType match {
        case NamedType(tid, typeArgs, Nil) =>
          resolutionCtx.resolveTypeSigAs[RuntimeTypeSignature](tid) match {
            case Some(tSig) =>
              val subst = tSig.typeParams.map(_.tid).zip(typeArgs).toMap
              val newSelfReferringPredPart = tSig.functions.values
                // TODO maybe can be generalized to functions that take arguments, based on the arguments found in the predicates of other types
                .filter(funSig => funSig.isPure && funSig.paramsWithoutThis.isEmpty && funSig.typeParams.isEmpty)
                .map { funSig =>
                  val invkTarget = InvocationTarget(funSig.functionName)
                  invkTarget.resolve(tSig, funSig, funSig.retType.substitute(subst, Map.empty))
                  Equality(
                    FunCall(itValue, invkTarget, List.empty, List.empty),
                    FunCall(idValDev, invkTarget, List.empty, List.empty)
                  )
                }.filterNot(solver.canProveImplication(originalPredicate, _))
                .foldLeft[Formula](BoolConst(true))(LogicalAnd(_, _))
              RefinedType(baseType, LogicalAnd(newSelfReferringPredPart, originalPredicate))
            case None => tpe
          }
        case _ => tpe
      }
    }
    computeJoin(expandedTypes)
  }

  def computeJoin(types: Type*)(using TypeParamsContext): Type =
    computeJoin(Iterable.from(types))

  def computeJoin(inputTypes: Iterable[Type])(using TypeParamsContext): Type = {
    inputTypes.flatMap(_.allTypeVariables).foreach(_.promoteAnyResolutionCandidate())

    val expandedTypes = SeqSet(inputTypes.flatMap { tpe =>
      tpe.withTypeVarsExpanded match {
        case UnionType(unitedTypes) => unitedTypes
        case TernaryType(cond, left, right) => List(left, right)
        case tpe => List(tpe)
      }
    })

    if (expandedTypes.exists(resolutionCtx.isCapabilityHoldingType)) {
      return UnionType(expandedTypes)
    }

    var nullableFlag = false

    val nonNullType = boundary {
      expandedTypes.size match {
        case 0 => NothingType
        case 1 => expandedTypes.head
        case _ =>
          val nonNullDealiasedTypes = expandedTypes.flatMap { rawType =>
            dealiasingCtx.dealiasType(rawType) match {
              case NullableType(nullatedType) =>
                nullableFlag = true
                Some(nullatedType)
              case NullType =>
                nullableFlag = true
                None
              case tpe => Some(tpe)
            }
          }
          nonNullDealiasedTypes.size match {
            case 0 => NullType
            case 1 => nonNullDealiasedTypes.head
            case _ => nonNullDealiasedTypes.find(superT => nonNullDealiasedTypes.forall(subtypingCtx.isSubtype(_, superT))).getOrElse {

              val namedTypes = mutable.LinkedHashSet.empty[NamedType]
              val closureTypes = mutable.LinkedHashSet.empty[ClosureType]
              val otherTypes = mutable.LinkedHashSet.empty[Type]

              val predicates = mutable.ListBuffer.empty[SeqSet[Formula]]

              def dispatch(tpe: Type): Unit = tpe match {
                case AnyType =>
                  boundary.break(AnyType)
                case NothingType => ()
                case StdLib.charType =>
                  otherTypes.addOne(tpe)
                case namedType: NamedType =>
                  namedTypes.addOne(namedType)
                case closureType: ClosureType =>
                  closureTypes.addOne(closureType)
                case RefinedType(baseType, predicate) =>
                  throw AssertionError("unexpected refined type")
                case intRangeType: IntRangeType =>
                  throw AssertionError("unexpected range type")
                case unionType: UnionType =>
                  throw AssertionError(s"unexpected ${classOf[UnionType].getSimpleName}: $unionType")
                case ternaryType: TernaryType =>
                  throw AssertionError("unexpected ternary type")
                case nullableType: NullableType =>
                  throw AssertionError(s"unexpected nullable type: $nullableType")
                case tv: TypeVariable =>
                  throw AssertionError("unexpected type variable")
                case tpe =>
                  otherTypes.addOne(tpe)
              }

              for (tpe <- nonNullDealiasedTypes) {
                val refType = tpe.withTypeVarsExpanded.asRefinedType(using globalValuesContext).flattenedRefinement
                dispatch(refType.baseType)
                predicates.addOne(refType.predicateAsSetOfConjuncts)
              }

              if (otherTypes.exists(_.baseTypeAssumingNoAlias == IntType)) {
                otherTypes.remove(StdLib.charType)
              }

              val unrefinedJoin = {
                if otherTypes.nonEmpty && (namedTypes.nonEmpty || closureTypes.nonEmpty) then AnyType
                else if otherTypes.size == 1 then otherTypes.head
                else if otherTypes.nonEmpty then AnyType
                else if namedTypes.isEmpty && closureTypes.nonEmpty then computeJoinOfClosures(closureTypes).getOrElse(AnyType)
                else if namedTypes.nonEmpty && closureTypes.isEmpty then computeJoinOfNamed(namedTypes).getOrElse {
                  UnionType(nonNullDealiasedTypes ++ (if nullableFlag then List(NullType) else List.empty))
                }
                else AnyType
              }
              
              val refType = RefinedType(unrefinedJoin, joinPredicates(predicates))
              simplifier.simplifyType(refType)
            }
          }
      }
    }

    if nullableFlag
    then NullableType(nonNullType)
    else nonNullType
  }

  def computeJoinOfNamed(types: Iterable[NamedType])(using TypeParamsContext): Option[NamedType] = {
    val typesToSubst = Map.from(for {
      case tpe@NamedType(tid, typeArgs, args) <- types
    } yield {
      tpe -> (resolutionCtx.resolveTypeSigAs[RuntimeTypeSignature](tid) match {
        case Some(tSig) =>
          tSig.typeParams.map(_.tid).zip(typeArgs).toMap
        case None =>
          Map.empty[TypeIdentifier, Type]
      })
    })
    val candidatesIdsIter = computeJoinOfTypeIds(types.map(_.typeName)).iterator
    while (candidatesIdsIter.hasNext) {
      val candidateSig = candidatesIdsIter.next()
      val candidateSubstOpt = boundary {
        val candidateSubstB = Map.newBuilder[TypeIdentifier, Type]
        for (tParam <- candidateSig.typeParams) yield {
          val instantiated = SeqSet(for ((tpe, tpeSubst) <- typesToSubst) yield {
            subtypingCtx.subToSuperSubst(tpe.typeName, candidateSig.id).get
              .apply(tParam.tid)
              .substitute(tpeSubst, Map.empty)
          })

          def checkAndSaveOrAbort(inferredTArg: Type) = {
            if (subtypingCtx.checkBounds(tParam, inferredTArg)) {
              candidateSubstB.addOne(tParam.tid -> inferredTArg)
            } else {
              boundary.break(None)
            }
          }

          tParam.variance match {
            case Invariant if instantiated.size == 1 =>
              candidateSubstB.addOne(tParam.tid -> instantiated.head)
            case Invariant => boundary.break(None)
            case Covariant =>
              checkAndSaveOrAbort(computeJoin(instantiated))
            case Contravariant =>
              checkAndSaveOrAbort(computeMeet(instantiated))
          }
        }
        Some(candidateSubstB.result())
      }
      candidateSubstOpt match {
        case Some(candidateSubst) =>
          return Some(candidateSig.toType(candidateSubst))
        case None => ()
      }
    }
    None
  }

  def computeJoinOfClosures(types: Iterable[ClosureType])(using TypeParamsContext): Option[ClosureType] = if types.isEmpty then None else {
    val paramLengthsMatch = types.map(_.params.size).toSet.size == 1
    val paramTypesMeetsB = List.newBuilder[Type]
    val paramTypesIterators = types.map(_.params.iterator)
    for (_ <- types.head.params) {
      paramTypesMeetsB.addOne(computeMeet(paramTypesIterators.map(_.next())))
    }
    val resultTypeJoin = computeJoin(types.map(_.result))
    val enforcedPure = types.forall(_.enforcedPure)
    Some(ClosureType(paramTypesMeetsB.result(), resultTypeJoin, enforcedPure))
  }

  def computeJoinOfTypeIds(types: Iterable[TypeIdentifier]): Iterable[RuntimeTypeSignature] = {
    val superTypeSigs = mutable.ListBuffer.empty[RuntimeTypeSignature]
    val worklist = mutable.Queue.empty[TypeIdentifier]
    val alreadySeen = mutable.Set.empty[TypeIdentifier]

    def enqueue(tid: TypeIdentifier): Unit = {
      if (!alreadySeen.contains(tid)) {
        worklist.enqueue(tid)
      }
    }

    for (tid <- types) {
      enqueue(tid)
    }
    while (worklist.nonEmpty) {
      val curr = worklist.dequeue()
      val currSigOpt = resolutionCtx.resolveTypeSigAs[RuntimeTypeSignature](curr)
      val isValidSupertypeOfAll = currSigOpt.isDefined && types.forall(tpe => subtypingCtx.subToSuperSubst(tpe, curr).isDefined)
      if (isValidSupertypeOfAll) {
        superTypeSigs.addOne(currSigOpt.get)
      } else currSigOpt.foreach { currSig =>
        for (superT <- currSig.directSupertypes) {
          if (superT.typeName != StdLib.anyObjTypeId) {
            enqueue(superT.typeName)
          }
        }
      }
    }

    superTypeSigs.toList.distinct
  }

  def computeJoinOfRanges(types: Iterable[IntRangeType]): Type = {

    def filterNoEmpty(bounds: Iterable[Option[Formula]], minOrMax: Iterable[Formula] => Option[Formula]): Option[Formula] = {
      if bounds.isEmpty || bounds.exists(_.isEmpty) then None
      else minOrMax(bounds.flatten)
    }

    mapUnboundedToInt {
      IntRangeType(
        filterNoEmpty(types.map(_.lowerBoundOpt), solver.intMin),
        filterNoEmpty(types.map(_.upperBoundOpt), solver.intMax)
      )
    }
  }

  def computeMeet(types: Type*)(using TypeParamsContext): Type =
    computeMeet(types.toList)

  def computeMeet(types: Iterable[Type])(using TypeParamsContext): Type = {
    types.flatMap(_.allTypeVariables).foreach(_.promoteAnyResolutionCandidate())

    val expandedTypes = SeqSet(types).map(_.withTypeVarsExpanded)
    if expandedTypes.size == 1 then expandedTypes.head
    else {

      var nullableFlag = true
      var knownNullFlag = false

      val dealiasedNonNullTypes = expandedTypes.flatMap { rawType =>
        dealiasingCtx.dealiasType(rawType) match {
          case NullableType(nullatedType) =>
            Some(nullatedType)
          case NullType =>
            knownNullFlag = true
            None
          case tpe =>
            nullableFlag = false
            Some(tpe)
        }
      }
      val rawMeet = {
        if dealiasedNonNullTypes.size == 1 then dealiasedNonNullTypes.head
        else if knownNullFlag && !nullableFlag then NothingType
        else dealiasedNonNullTypes.find(subT => dealiasedNonNullTypes.forall(superT => subtypingCtx.isSubtype(subT, superT))) match {
          case Some(meet) => meet
          case None =>
            dealiasedNonNullTypes.asIterableOfType[IntRangeType] match {
              case Some(ranges) => computeMeetOfRanges(ranges)
              case None => dealiasedNonNullTypes.lastOption.getOrElse(AnyType)
            }
        }
      }
      simplifier.simplifyType {
        if nullableFlag
        then NullableType(rawMeet)
        else rawMeet
      }
    }
  }

  def computeMeetOfRanges(types: Iterable[IntRangeType])(using TypeParamsContext): Type = {
    val lowerBounds = solver.discardNonMaxs(types.flatMap(_.lowerBoundOpt))
    val upperBounds = solver.discardNonMins(types.flatMap(_.upperBoundOpt))
    val minMaxTypes = rangesFromBounds(lowerBounds, upperBounds)
    val rawMeet = IntersectionType(minMaxTypes)
    mapUnboundedToInt {
      types.find { tpe =>
        subtypingCtx.isSubtype(tpe, rawMeet) && !subtypingCtx.isSubtype(rawMeet, tpe)
      }.getOrElse(rawMeet)
    }
  }

  def joinPredicates(predicates: collection.Seq[SeqSet[Formula]]) = {
    predicates.flatten.flatMap(cp => {

        def filterFormula(f: Formula): Option[Formula] =
          Option.when(predicates.forall(_.exists(solver.canProveImplication(_, f))))(f)

        filterFormula(cp).orElse {
          cp match {
            case Equality(lhs, rhs) =>
              filterFormula(LessOrEq(lhs, rhs))
                .orElse(filterFormula(LessOrEq(rhs, lhs)))
            case _ => None
          }
        }
      }).distinct
      .foldLeft[Formula](BoolConst(true))(LogicalAnd(_, _))
  }

  private def mapUnboundedToInt(tpe: Type): Type = tpe match {
    case IntRangeType(None, None) => IntType
    case tpe => tpe
  }

  private def rangesFromBounds(lowerBounds: Iterable[Formula], upperBounds: Iterable[Formula]) = {
    lowerBounds.zip(upperBounds).map(IntRangeType(_, _))
      ++ lowerBounds.drop(upperBounds.size).map(IntRangeType.ofLowerBound)
      ++ upperBounds.drop(lowerBounds.size).map(IntRangeType.ofUpperBound)
  }

}
