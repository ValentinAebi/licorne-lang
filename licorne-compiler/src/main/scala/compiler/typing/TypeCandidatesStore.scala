package compiler.typing

import compiler.irs.ircorne.Formulas.{Formula, IdValue}
import compiler.lang.Types
import compiler.lang.Types.{RefinedType, Type}
import compiler.typing.contexts.SubtypingContext.SubtypeCheckingMode
import compiler.typing.contexts.{ResolutionContext, SubtypingContext, TypeParamsContext}
import compiler.valproxies.ProxyStore

import scala.collection.mutable


final class TypeCandidatesStore {
  private val candidates = mutable.Map.empty[IdValue, mutable.LinkedHashSet[Type]]
  private val uniqueCandidates = mutable.Map.empty[IdValue, Type]
  private val relativeCandidates = mutable.Map.empty[IdValue, mutable.LinkedHashSet[IdValue]]

  def discardUnresolvedCandidates(): Unit = {
    candidates.mapValuesInPlace { (_, candidatesSet) =>
      candidatesSet.map(_.withTypeVarsExpanded)
        .filter(_.allTypeVariables.isEmpty)
    }
  }

  def offerCandidate(idVal: IdValue, tpe: Type)(using tpCtx: TypeParamsContext, proxyStore: ProxyStore, resolCtx: ResolutionContext, subtypingCtx: SubtypingContext): Unit = {
    if (uniqueCandidates.contains(idVal)) {
      return
    }
    // always add the stronger predicates first, so that the typer tries them first
    val devType = tpe.withDependenciesTransformed(proxyStore.developNearest(_))
    val candidatesList = candidates.getOrElseUpdate(idVal, mutable.LinkedHashSet.empty)
    candidatesList.filterInPlace(!subtypingCtx.isSubtype(tpe, _)(using SubtypeCheckingMode.CheckOnly))
    devType match {
      case Types.NullableType(nullatedType) =>
        candidatesList.add(nullatedType)
      case Types.RefinedType(baseType, predicate) =>
        val disjuncts = predicate.splitDisjuncts
        if (disjuncts.size >= 2) {
          for (disjunct <- disjuncts) {
            candidatesList.add(RefinedType(baseType, disjunct))
          }
        }
      case _ => ()
    }
    candidatesList.add(devType)
    devType match {
      case devType@Types.RefinedType(baseType, predicate) =>
        val conjuncts = predicate.splitConjuncts
        if (conjuncts.size >= 2) {
          for (conjunct <- conjuncts) {
            candidatesList.add(RefinedType(baseType, conjunct))
          }
        }
        candidatesList.add(baseType)
      case _ => ()
    }
  }

  def setUniqueCandidate(idVal: IdValue, tpe: Type): Unit = {
    uniqueCandidates.put(idVal, tpe)
  }

  def addRelativeCandidate(idValue: IdValue, cand: IdValue): Unit = {
    relativeCandidates.getOrElseUpdate(idValue, mutable.LinkedHashSet.empty).add(cand)
  }

  def getCandidates(idVal: IdValue): Iterable[Type] = {
    uniqueCandidates.get(idVal) match {
      case Some(uniqueCandidate) => List(uniqueCandidate)
      case None => candidates.get(idVal) match {
        case Some(candidatesRaw) =>
          val candidatesExp = candidatesRaw.map(_.withTypeVarsExpanded)
          candidates(idVal) = candidatesExp
          candidatesExp
        case None => List.empty
      }
    }
  }

  def getRelativeCandidates(idVal: IdValue): Iterable[IdValue] =
    relativeCandidates.getOrElse(idVal, List.empty)

  override def toString: String =
    uniqueCandidates.map((idVal, cand) => s"$idVal -> $cand").mkString("unique: {\b", ",\n", "\n}")
      ++ candidates.map { (idVal, candidates) =>
      s"   $idVal: ${candidates.mkString("{ ", ", ", " }")}"
    }.mkString("regular: {\n", ",\n", "\n}")

}

object TypeCandidatesStore {
  def newEmpty: TypeCandidatesStore = TypeCandidatesStore()
}
