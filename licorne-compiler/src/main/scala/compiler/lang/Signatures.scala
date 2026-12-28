package compiler.lang

import compiler.identifiers.{FunOrVarId, Identifier, TypeIdentifier}
import compiler.irs.ircorne.Formulas.{Equality, Formula, IdValue, NamedIdValue, ParamIdValue}
import compiler.irs.ircorne.IRcorne.Scope
import compiler.lang.Field.StableField
import compiler.lang.Keyword.Super
import compiler.lang.Purity
import compiler.lang.Types.{NamedType, RefinedType, Type, TypeVariable}
import compiler.pipeline.CompilationStep
import compiler.reporting.Errors.ErrorReporter
import compiler.reporting.Position
import compiler.util.{SeqSet, mapVals}
import compiler.valuesconversion.GlobalValuesContext

import scala.collection.immutable.SeqMap

trait DeclSignature {
  def sigName: Identifier

  def typeParams: List[TypeParamInfo]

  def typeVarsWithDescr: SeqSet[(TypeVariable, String)]

  def sigScope: Scope

  def declPosOpt: Option[Position]
}

final case class FunctionSignature(
                                    ownerName: TypeIdentifier,
                                    functionName: FunOrVarId,
                                    typeParams: List[FunctionTypeParamInfo],
                                    paramsInclThis: SeqMap[NamedIdValue, Type],
                                    precondOpt: Option[Formula],
                                    retType: Type,
                                    sigScope: Scope,
                                    visibility: FuncVisibility,
                                    overridability: Overridability,
                                    purity: Purity,
                                    publicBodySummaryOpt: Option[Formula],
                                    declPosOpt: Option[Position],
                                    isSyntheticAccessor: Boolean
                                  ) extends DeclSignature, ExecutionEnvironment {

  override def sigName: Identifier = functionName

  val (receiverVal: NamedIdValue, receiverType: Type) = paramsInclThis.head

  def ownerAndDescr: (TypeIdentifier, FunctionDescriptor) = (ownerName, descriptor)

  def descriptor: FunctionDescriptor = FunctionDescriptor(functionName, paramsWithoutThis.size)

  def paramsWithoutThis: Iterable[(NamedIdValue, Type)] = paramsInclThis.tail

  def isPure: Boolean = purity == Purity.Pure

  def retTypePossiblyRefinedWithBodyNoSimplify(using globalValsCtx: GlobalValuesContext): Type = publicBodySummaryOpt match {
    case Some(bodySummary) => RefinedType(retType, Equality(globalValsCtx.itValue, bodySummary))
    case None => retType
  }

  def smtFunctionCode: String =
    functionName.toString ++ "$" ++ paramsWithoutThis.map((param, tpe) => s"${param}_$tpe").mkString("$")

  def isMain: Boolean = functionName.stringId == "main"

  override def expectedResultType: Type = retType

  override def reportImpurity(msg: String, posOpt: Option[Position], er: ErrorReporter)(using CompilationStep): Unit = if (isPure) {
    er.reportError(msg, posOpt)
  }

  override def typeVarsWithDescr: SeqSet[(TypeVariable, String)] = SeqSet(
    typeParams.flatMap { tp =>
      tp.upperBoundOpt.toList.flatMap(_.allTypeVariables).map(_ -> s"upper bound of type variable ${tp.tid}")
        ++ tp.lowerBoundOpt.toList.flatMap(_.allTypeVariables).map(_ -> s"lower bound of type variable ${tp.tid}")
    } ++ paramsInclThis.flatMap { (idVal, tpe) =>
      tpe.allTypeVariables.map(_ -> s"type of parameter ${idVal.name}")
    } ++ retType.allTypeVariables.map(_ -> s"return type of method $functionName")
  )

  def substitute(newOwnerName: TypeIdentifier, typesSubst: Map[TypeIdentifier, Type]): FunctionSignature = FunctionSignature(
    newOwnerName,
    functionName,
    typeParams,
    paramsInclThis.mapVals(_.substitute(typesSubst, Map.empty)),
    precondOpt,
    retType.substitute(typesSubst, Map.empty),
    sigScope,
    visibility,
    overridability,
    purity,
    publicBodySummaryOpt,
    declPosOpt,
    isSyntheticAccessor
  )

  override def toString: String = {
    val sb = StringBuilder()
    if (isPure) {
      sb.append(Purity.Pure).append(" ")
    }
    sb.append(visibility).append(" ").append(ownerName).append(".").append(functionName)
    printListIfNonEmpty(typeParams, "[", "]", sb)
    printListIfNonEmpty(paramsInclThis, "(", "", sb) { case (param, tpe) => s"$param: $tpe" }
    precondOpt.foreach { precond =>
      sb.append(s"${Keyword.Where} ").append(precond)
    }
    sb.append(")")
    sb.append(" -> ").append(retType)
    sb.toString()
  }
}

final case class EffectSignature(
                                  effectName: TypeIdentifier,
                                  typeParams: List[FunctionTypeParamInfo],
                                  params: SeqMap[FunOrVarId, (Type, NamedIdValue)],
                                  resumeType: Type,
                                  visibility: TypeVisibility,
                                  sigScope: Scope,
                                  declPosOpt: Option[Position]
                                ) extends DeclSignature {
  override def sigName: Identifier = effectName

  override def typeVarsWithDescr: SeqSet[(TypeVariable, String)] = SeqSet(
    typeParams.flatMap { tp =>
      tp.upperBoundOpt.toList.flatMap(_.allTypeVariables).map(_ -> s"upper bound of type variable ${tp.tid}")
        ++ tp.lowerBoundOpt.toList.flatMap(_.allTypeVariables).map(_ -> s"lower bound of type variable ${tp.tid}")
    } ++ params.flatMap { case (id, (tpe, idVal)) =>
      tpe.allTypeVariables.map(_ -> s"type of parameter $id")
    } ++ resumeType.allTypeVariables.map(_ -> s"resumption type of effect $effectName")
  )
}

private def printListIfNonEmpty[T](ls: Iterable[T], opening: String, closing: String, sb: StringBuilder): Unit =
  printListIfNonEmpty(ls, opening, closing, sb)((t: T) => t.toString)

private def printListIfNonEmpty[T](ls: Iterable[T], opening: String, closing: String, sb: StringBuilder)(paramsToStr: T => String): Unit = {
  if (ls.nonEmpty) {
    sb.append(opening)
    val iter = ls.iterator
    while (iter.hasNext) {
      sb.append(paramsToStr(iter.next()))
      if (iter.hasNext) {
        sb.append(", ")
      }
    }
    sb.append(closing)
  }
}

sealed trait TypeSignature extends DeclSignature {
  def id: TypeIdentifier

  def typeParams: List[TypeTypeParamInfo]

  def params: SeqMap[FunOrVarId, (Type, IdValue)]

  def directSupertypes: List[NamedType]

  def visibility: TypeVisibility

  override def sigName: TypeIdentifier = id

  override def typeVarsWithDescr: SeqSet[(TypeVariable, String)] = SeqSet(
    typeParams.flatMap { tp =>
      tp.upperBoundOpt.toList.flatMap(_.allTypeVariables).map(_ -> s"upper bound of type variable ${tp.tid}")
        ++ tp.lowerBoundOpt.toList.flatMap(_.allTypeVariables).map(_ -> s"lower bound of type variable ${tp.tid}")
    } ++ params.flatMap { case (paramId, (tpe, _)) =>
      tpe.allTypeVariables.map(_ -> s"type of parameter $paramId")
    } ++ directSupertypes.flatMap(st => st.allTypeVariables.map(_ -> s"supertype $st of $id"))
  )

  def toType(typesSubst: scala.collection.Map[TypeIdentifier, Type], paramsSubst: scala.collection.Map[IdValue, Formula] = Map.empty): NamedType = {
    NamedType(id,
      typeParams.map(tp => typesSubst.getOrElse(tp.tid, NamedType(tp.tid, List.empty, List.empty))),
      params.map {
        case (paramId, (paramType, paramVal)) => paramsSubst.getOrElse(paramVal, paramVal)
      }.toList
    )
  }

  def varianceOf(tParam: TypeIdentifier): Option[Variance] =
    typeParams.find(_._1 == tParam).map(_._2)
}

final case class TypeAliasSignature(
                                     id: TypeIdentifier,
                                     typeParams: List[TypeTypeParamInfo],
                                     params: SeqMap[FunOrVarId, (Type, IdValue)],
                                     rhs: Type,
                                     visibility: TypeVisibility,
                                     isOpaque: Boolean,
                                     sigScope: Scope,
                                     declPosOpt: Option[Position]
                                   ) extends TypeSignature {
  override def directSupertypes: List[NamedType] = List.empty
}

sealed trait RuntimeTypeSignature extends TypeSignature {
  override def params: SeqMap[FunOrVarId, (Type, IdValue)] = SeqMap.empty

  def fields: SeqMap[FunOrVarId, Field]

  def stableExposedFields: SeqMap[FunOrVarId, StableField]

  val functions: Map[FunctionDescriptor, FunctionSignature]

  def directSupertypes: List[NamedType]
}

sealed trait ConcreteTypeSig extends RuntimeTypeSignature

sealed trait UserInstantiableTypeSig extends ConcreteTypeSig {
  def constructorParams: SeqMap[FunOrVarId, ConstructorParam]

  def encapsulatedFields: SeqMap[FunOrVarId, Field]

  def stableExposedFields: SeqMap[FunOrVarId, StableField] = {
    fields.filter((id, fld) => fld.isStable && constructorParams.contains(id))
    val stableExposedFieldsB = SeqMap.newBuilder[FunOrVarId, StableField]
    fields.foreach {
      case (id, fld: StableField) if constructorParams.contains(id) =>
        stableExposedFieldsB.addOne(id, fld)
      case _ => ()
    }
    stableExposedFieldsB.result()
  }

  override def fields: SeqMap[FunOrVarId, Field] =
    constructorParams.filter(_._2.isInstanceOf[Field]).mapVals(_.asInstanceOf[Field]) ++ encapsulatedFields
}

sealed trait AbstractTypeSig extends RuntimeTypeSignature {
  override def fields: SeqMap[FunOrVarId, Field] = SeqMap.empty

  override def stableExposedFields: SeqMap[FunOrVarId, Field.StableField] = SeqMap.empty
}

sealed trait EncapsulatedTypeSig extends RuntimeTypeSignature

sealed trait UnencapsulatedTypeSig extends RuntimeTypeSignature {
  this: RuntimeTypeSignature =>
  def directSupertypes: List[NamedType]
}

sealed trait TypeParametricTypeSig extends RuntimeTypeSignature {
  this: TypeSignature =>

  def typeParams: List[TypeTypeParamInfo]
}

final case class InterfaceSignature(
                                     id: TypeIdentifier,
                                     typeParams: List[TypeTypeParamInfo],
                                     functions: Map[FunctionDescriptor, FunctionSignature],
                                     directSupertypes: List[NamedType],
                                     visibility: TypeVisibility,
                                     sigScope: Scope,
                                     declPosOpt: Option[Position]
                                   )
  extends RuntimeTypeSignature, AbstractTypeSig, TypeParametricTypeSig, EncapsulatedTypeSig

final case class ClassSignature(
                                 id: TypeIdentifier,
                                 typeParams: List[TypeTypeParamInfo],
                                 constructorParams: SeqMap[FunOrVarId, ConstructorParam],
                                 encapsulatedFields: SeqMap[FunOrVarId, Field],
                                 functions: Map[FunctionDescriptor, FunctionSignature],
                                 directSupertypes: List[NamedType],
                                 visibility: TypeVisibility,
                                 sigScope: Scope,
                                 declPosOpt: Option[Position]
                               )
  extends RuntimeTypeSignature, ConcreteTypeSig, TypeParametricTypeSig, EncapsulatedTypeSig, UserInstantiableTypeSig {

}

final case class ClassFieldInfo(tpe: Type, isReassignable: Boolean)

final case class ObjectSignature(
                                  id: TypeIdentifier,
                                  functions: Map[FunctionDescriptor, FunctionSignature],
                                  directSupertypes: List[NamedType],
                                  visibility: TypeVisibility,
                                  sigScope: Scope,
                                  declPosOpt: Option[Position]
                                )
  extends RuntimeTypeSignature, ConcreteTypeSig, EncapsulatedTypeSig {
  override def typeParams: List[TypeTypeParamInfo] = List.empty

  override def fields: SeqMap[FunOrVarId, Field] = SeqMap.empty

  override def stableExposedFields: SeqMap[FunOrVarId, Field.StableField] = SeqMap.empty
}

final case class SealedInterfaceSignature(
                                           id: TypeIdentifier,
                                           typeParams: List[TypeTypeParamInfo],
                                           functions: Map[FunctionDescriptor, FunctionSignature],
                                           directSupertypes: List[NamedType],
                                           directSubtypes: SeqSet[TypeIdentifier],
                                           visibility: TypeVisibility,
                                           sigScope: Scope,
                                           declPosOpt: Option[Position]
                                         )
  extends RuntimeTypeSignature, AbstractTypeSig, UnencapsulatedTypeSig, TypeParametricTypeSig {
  override def fields: SeqMap[FunOrVarId, Field] = SeqMap.empty
}

final case class DataclassSignature(
                                     id: TypeIdentifier,
                                     typeParams: List[TypeTypeParamInfo],
                                     constructorParams: SeqMap[FunOrVarId, StableField],
                                     functions: Map[FunctionDescriptor, FunctionSignature],
                                     directSupertypes: List[NamedType],
                                     visibility: TypeVisibility,
                                     sigScope: Scope,
                                     declPosOpt: Option[Position]
                                   )
  extends RuntimeTypeSignature, ConcreteTypeSig, UnencapsulatedTypeSig, TypeParametricTypeSig, UserInstantiableTypeSig {
  override def encapsulatedFields: SeqMap[FunOrVarId, Field] = SeqMap.empty
}

sealed trait ConstructorParam {
  def id: FunOrVarId

  def value: NamedIdValue

  def tpe: Type

  def defaultInitializerOpt: Option[Formula]

  def hasAutoAccessor: Boolean
}

final case class NonFieldConstructorParam(id: FunOrVarId, tpe: Type, value: NamedIdValue, defaultInitializerOpt: Option[Formula]) extends ConstructorParam {
  override def hasAutoAccessor: Boolean = false

  override def toString: String = s"$id: $tpe"
}

enum Field extends ConstructorParam {
  case ReassignableField(id: FunOrVarId, tpe: Type, value: NamedIdValue, defaultInitializerOpt: Option[Formula])
  case StableField(id: FunOrVarId, tpe: Type, value: ParamIdValue, isPublishedAsMethod: Boolean, defaultInitializerOpt: Option[Formula])

  def isStable: Boolean = this match {
    case _: ReassignableField => false
    case _: StableField => true
  }

  override def hasAutoAccessor: Boolean = this match {
    case Field.ReassignableField(id, tpe, value, defaultInitializerOpt) => false
    case Field.StableField(id, tpe, value, isPublishedAsMethod, defaultInitializerOpt) => isPublishedAsMethod
  }

  override def toString: String = this match {
    case Field.ReassignableField(id, tpe, value, defaultInitializer) => s"${Keyword.Var} $id: $tpe"
    case Field.StableField(id, tpe, value, isPublished, defaultInitializer) =>
      val maybePublic = if isPublished then Keyword.Public else Keyword.Val
      s"$maybePublic $value: $tpe"
  }
}

sealed trait TypeParamInfo {
  val tid: TypeIdentifier
  val upperBoundOpt: Option[Type]
  val lowerBoundOpt: Option[Type]

  // TODO handle type parameters with another type parameter as upper bound during erasure
  //  This means checking all occurrences of upperBoundOpt.getOrElse(NullableType(AnyType))

  def varianceOpt: Option[Variance]
}

final case class TypeTypeParamInfo(tid: TypeIdentifier, variance: Variance, upperBoundOpt: Option[Type], lowerBoundOpt: Option[Type]) extends TypeParamInfo {
  override def varianceOpt: Option[Variance] = Some(variance)

  def toFunTypeParamInfo: FunctionTypeParamInfo = FunctionTypeParamInfo(tid, upperBoundOpt, lowerBoundOpt)

  override def toString: String =
    s"${varianceDescr(variance)}$tid${boundDescr(":", upperBoundOpt)}${boundDescr(Super.str, lowerBoundOpt)}"
}

final case class FunctionTypeParamInfo(tid: TypeIdentifier, upperBoundOpt: Option[Type], lowerBoundOpt: Option[Type]) extends TypeParamInfo {
  override def varianceOpt: Option[Variance] = None

  override def toString: String =
    s"$tid${boundDescr(":", upperBoundOpt)}${boundDescr(Super.str, lowerBoundOpt)}"
}

private def varianceDescr(variance: Variance): String = variance match {
  case Variance.Invariant => ""
  case Variance.Covariant => Keyword.Out.toString + " "
  case Variance.Contravariant => Keyword.In.toString + " "
}

private def boundDescr(colonOrSuper: String, boundOpt: Option[Type]): String = boundOpt match {
  case Some(bound) => s" $colonOrSuper $bound"
  case None => ""
}
