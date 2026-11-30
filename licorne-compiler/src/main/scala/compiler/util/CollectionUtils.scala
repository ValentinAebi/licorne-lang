package compiler.util

import java.util
import scala.collection
import scala.collection.immutable
import scala.collection.mutable
import scala.reflect.ClassTag

extension [T](iterable: Iterable[T]) def asIterableOfType[U <: T : ClassTag]: Option[Iterable[U]] = {
  val resultB = Iterable.newBuilder[U]
  val iter = iterable.iterator
  while (iter.hasNext) {
    iter.next() match {
      case u: U =>
        resultB.addOne(u)
      case _ =>
        return None
    }
  }
  Some(resultB.result())
}

extension [T : ClassTag](iterable: Iterable[Option[T]]) def flattenIfAllDefined: Option[Iterable[T]] =
  iterable.asIterableOfType[Some[T]].map(_.map(_.value))

extension [T](iterable: Iterable[T]) def filterIsInstance[U : ClassTag]: Iterable[U] =
  iterable.flatMap {
    case u: U => Some(u)
    case _ => None
  }

extension [T](iterable: Iterable[T]) def findInstance[U: ClassTag](pred: U => Boolean = (_: U) => true): Option[U] =
  iterable.iterator.flatMap {
    case u: U if pred(u) => Some(u)
    case _ => None
  }.find(_ => true)

extension [A, B](map: Map[A, B]) def mapVals[C](f: B => C): Map[A, C] =
  map.map((a, b) => (a, f(b)))

extension [A, B](map: immutable.SeqMap[A, B]) def mapVals[C](f: B => C): immutable.SeqMap[A, C] =
  map.map((a, b) => (a, f(b)))

extension [A, B](map: mutable.Map[A, B]) def mapVals[C](f: B => C): mutable.Map[A, C] =
  map.map((a, b) => (a, f(b)))

extension [A, B](ls: List[(A, B)]) def mapVals[C](f: B => C): List[(A, C)] =
  ls.map((a, b) => (a, f(b)))
  
extension [A, B](iterable: Iterable[(A, B)]) def valuesGroupedByKey: Map[A, Iterable[B]] =
  iterable.groupBy(_._1).map((groupKey, group) => groupKey -> group.map(_._2))

extension [T](iterable: Iterable[T]) def findUnique(cond: T => Boolean): Option[T] = {
  val filtered = iterable.filter(cond)
  Option.when(filtered.size == 1)(filtered.head)
}

extension [A, B1](left: Map[A, B1]) def combine[B2, B3](right: Map[A, B2])(f: (Option[B1], Option[B2]) => Option[B3]): Map[A, B3] =
  doCombine(left, right, Map.newBuilder[A, B3], f)

extension [A, B1](left: collection.SeqMap[A, B1]) def combineInOrder[B2, B3](right: collection.SeqMap[A, B2])(f: (Option[B1], Option[B2]) => Option[B3]): collection.SeqMap[A, B3] =
  doCombine(left, right, collection.SeqMap.newBuilder[A, B3], f)

extension [A, B1](left: Map[A, B1]) def mergeCombine[B2, B3 >: B1 | B2](right: Map[A, B2])(f: (B1, B2) => B3): Map[A, B3] =
  left.combine(right)(mergeOnlyOnConflict(f))

extension [A, B1](left: collection.SeqMap[A, B1]) def mergeCombineInOrder[B2, B3 >: B1 | B2](right: collection.SeqMap[A, B2])(f: (B1, B2) => B3): collection.SeqMap[A, B3] =
  left.combineInOrder(right)(mergeOnlyOnConflict(f))

private def doCombine[A, B1, B2, B3, M](left: collection.Map[A, B1], right: collection.Map[A, B2], builder: mutable.Builder[(A, B3), M], f: (Option[B1], Option[B2]) => Option[B3]): M = {
  for {
    a <- left.keys ++ right.keys
    b <- f(left.get(a), right.get(a))
  } {
    builder.addOne(a -> b)
  }
  builder.result()
}

private def mergeOnlyOnConflict[B1, B2, B3 >: B1 | B2](f: (B1, B2) => B3)(left: Option[B1], right: Option[B2]): Option[B3] = (left, right) match {
  case (Some(b1), Some(b2)) => Some(f(b1, b2))
  case (sb1@Some(_), None) => sb1
  case (None, sb2@Some(_)) => sb2
  case (None, None) => None
}

def javaIterToList[T](iter: java.util.Iterator[T]): List[T] = {
  val b = List.newBuilder[T]
  while (iter.hasNext) {
    b.addOne(iter.next())
  }
  b.result()
}

extension [T](iterable: Iterable[T]) def toJavaUtilList: java.util.List[T] = {
  val javaList = new util.ArrayList[T]()
  iterable.foreach(javaList.add)
  javaList
}
