package compiler.ircornegen

import compiler.identifiers.TypeIdentifier

import scala.collection.mutable


final class ClosuresNamer {
  private val closureNames = mutable.ListBuffer.empty[TypeIdentifier]
  private var nextUid = 0L

  def mkClosureName(packagePrefixes: List[String], closureOwnerDescrOpt: Option[String]): TypeIdentifier =
    mkName(packagePrefixes, closureOwnerDescrOpt, "Closure")
    
  def mkEffectHandlerName(packagePrefixes: List[String], closureOwnerDescrOpt: Option[String]): TypeIdentifier =
    mkName(packagePrefixes, closureOwnerDescrOpt, "Handler")

  private def mkName(packagePrefixes: List[String], closureOwnerDescrOpt: Option[String], classNamePrefix: String): TypeIdentifier = {
    val uid = nextUid
    nextUid += 1
    val closureOwnerDescr = closureOwnerDescrOpt.getOrElse("$$anonymous")
    val closureName = TypeIdentifier(packagePrefixes, classNamePrefix + "$" + uid + "$" + closureOwnerDescr)
    closureNames.addOne(closureName)
    closureName
  }
  
  def closures: Iterable[TypeIdentifier] = closureNames.toList

}
