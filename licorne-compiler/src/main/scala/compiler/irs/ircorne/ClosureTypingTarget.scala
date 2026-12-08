package compiler.irs.ircorne

import compiler.irs.ircorne.Formulas.{Formula, IdValue}
import compiler.lang.Types.ClosureType

import java.util.Objects
import scala.collection

final class ClosureTypingTarget extends CallableTarget {
  private var typeOpt = Option.empty[ClosureType]
  private var unresolvableFlag = false

  override def isResolved: Boolean = typeIfResolved.isDefined

  override def isProvablyPure: Boolean =
    typeIfResolved.exists(_.enforcedPure)

  override def isUnresolvable: Boolean = unresolvableFlag

  override def markUnresolvable(): Unit = {
    unresolvableFlag = true
  }

  def copy: ClosureTypingTarget = {
    val copyTarget = new ClosureTypingTarget
    copyTarget.typeOpt = this.typeOpt
    copyTarget.unresolvableFlag = this.unresolvableFlag
    copyTarget
  }

  def typeIfResolved: Option[ClosureType] = typeOpt

  def getTypeUnsafe: ClosureType = typeIfResolved.get

  def resolve(tpe: ClosureType): Unit = {
    if (isResolved) {
      throw IllegalStateException(classOf[ClosureTypingTarget].getSimpleName + " resolved more than once")
    }
    typeOpt = Some(tpe)
  }

  def substClosureType(valsSubst: collection.Map[IdValue, Formula]): Unit = {
    typeOpt = typeOpt.map(_.substitute(Map.empty, valsSubst).asInstanceOf[ClosureType])
  }

  override def equals(obj: Any): Boolean = obj match {
    case obj: ClosureTypingTarget =>
      this.typeOpt == obj.typeOpt &&
        this.unresolvableFlag == obj.unresolvableFlag
    case _ => false
  }

  override def hashCode(): Int = Objects.hash(typeOpt, unresolvableFlag)

}
