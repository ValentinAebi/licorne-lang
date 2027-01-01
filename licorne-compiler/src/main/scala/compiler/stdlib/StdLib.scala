package compiler.stdlib

import compiler.identifiers.{FunOrVarId, NormalFunOrVarId, TypeIdentifier}
import compiler.lang.{FunctionDescriptor, FunctionSignature}
import compiler.lang.Types.NamedType

object StdLib {
  
  def hasReceiver(recId: TypeIdentifier)(sig: FunctionSignature): Boolean = sig.receiverType match {
    case NamedType(tid, _, _) => tid == recId
    case _ => false
  }
  
  def isFunc(recId: TypeIdentifier, desc: FunctionDescriptor)(sig: FunctionSignature): Boolean =
    isFunc(recId, desc.funId, desc.paramsCnt)(sig)

  def isFunc(recId: TypeIdentifier, funId: FunOrVarId, paramsCnt: Int)(sig: FunctionSignature): Boolean =
    hasReceiver(recId)(sig) && sig.functionName == funId && sig.paramsWithoutThis.size == paramsCnt

  val stdLibPackageName: String = "licorne"

  val licornePkgPrefix: List[String] = List(stdLibPackageName)

  // licorne.core
  val licorneCorePkgPrefix: List[String] = licornePkgPrefix :+ "core"
  val indexedTypeId: TypeIdentifier = TypeIdentifier(licorneCorePkgPrefix, "Indexed")
  val indexableTypeId: TypeIdentifier = TypeIdentifier(licorneCorePkgPrefix, "Indexable")
  val getFunId: FunOrVarId = NormalFunOrVarId("get")
  val sizeFunId: FunOrVarId = NormalFunOrVarId("size")
  val arrayTypeId: TypeIdentifier = TypeIdentifier(licorneCorePkgPrefix, "Array")
  val arrayLTypeId: TypeIdentifier = TypeIdentifier(licorneCorePkgPrefix, "ArrayL")
  val arrayLMinTypeId: TypeIdentifier = TypeIdentifier(licorneCorePkgPrefix, "ArrayLMin")
  val arraySetFunId: FunOrVarId = NormalFunOrVarId("set")
  val arraySizeFunId: FunOrVarId = NormalFunOrVarId("size")
  val countTypeId: TypeIdentifier = TypeIdentifier(licorneCorePkgPrefix, "Cnt")
  val indexTypeId: TypeIdentifier = TypeIdentifier(licorneCorePkgPrefix, "Idx")
  val nonZeroIntTypeId: TypeIdentifier = TypeIdentifier(licorneCorePkgPrefix, "NonZeroInt")
  val charTypeId: TypeIdentifier = TypeIdentifier(licorneCorePkgPrefix, "Char")
  val charType: NamedType = NamedType(charTypeId, List.empty, List.empty)
  val iteratorTypeId: TypeIdentifier = TypeIdentifier(licorneCorePkgPrefix, "Iterator")
  val hasNextFunId: FunOrVarId = NormalFunOrVarId("hasNext")
  val nextFunId: FunOrVarId = NormalFunOrVarId("next")
  val autoIteratorFunId: FunOrVarId = NormalFunOrVarId("iterator___")
  val anyObjTypeId: TypeIdentifier = TypeIdentifier(licorneCorePkgPrefix, "AnyObj")
  val anyObjType = NamedType(anyObjTypeId, List.empty, List.empty)

  // licorne.core.String
  val stringTypeId: TypeIdentifier = TypeIdentifier(licorneCorePkgPrefix, "String")
  val stringType: NamedType = NamedType(StdLib.stringTypeId, List.empty, List.empty)
  val stringLengthFunId: FunOrVarId = NormalFunOrVarId("length")
  val stringIsEmptyFunId: FunOrVarId = NormalFunOrVarId("isEmpty")
  val stringConcatFunId: FunOrVarId = NormalFunOrVarId("concat")
  val stringStartsWithFunId: FunOrVarId = NormalFunOrVarId("startsWith")
  val stringEndsWithFunId: FunOrVarId = NormalFunOrVarId("endsWith")
  val stringIndentFunId: FunOrVarId = NormalFunOrVarId("indent")
  val stringRepeatFunId: FunOrVarId = NormalFunOrVarId("repeat")
  val stringReplaceFunId: FunOrVarId = NormalFunOrVarId("replace")
  val stringSubstringFunId: FunOrVarId = NormalFunOrVarId("substring")
  val stringToUpperCaseFunId: FunOrVarId = NormalFunOrVarId("toUpperCase")
  val stringToLowerCaseFunId: FunOrVarId = NormalFunOrVarId("toLowerCase")
  val stringCharAtFunId: FunOrVarId = NormalFunOrVarId("charAt")
  val stringJavaIndexOfFunId: FunOrVarId = NormalFunOrVarId("javaIndexOf")
  val stringJavaLastIndexOfFunId: FunOrVarId = NormalFunOrVarId("javaLastIndexOf")
  
  val stringLTypeId: TypeIdentifier = TypeIdentifier(licorneCorePkgPrefix, "StringL")
  val stringLMinTypeId: TypeIdentifier = TypeIdentifier(licorneCorePkgPrefix, "StringLMin")

  // licorne.core.Strings
  val stringsTypeId: TypeIdentifier = TypeIdentifier(licorneCorePkgPrefix, "Strings")
  val stringificationFunId: FunOrVarId = NormalFunOrVarId("str")

  // licorne.core.Assertions
  val assertionsTypeId: TypeIdentifier = TypeIdentifier(licorneCorePkgPrefix, "Assertions")
  val assertFunId: FunOrVarId = NormalFunOrVarId("assert")
  val requireFunId: FunOrVarId = NormalFunOrVarId("require")

  // licorne.io
  val licorneIoPkgPrefix: List[String] = licornePkgPrefix :+ "io"
  val consoleTypeId: TypeIdentifier = TypeIdentifier(licorneIoPkgPrefix, "Console")
  val consolePrintFunId: FunOrVarId = NormalFunOrVarId("print")
  val consolePrintlnFunId: FunOrVarId = NormalFunOrVarId("println")
  val consoleReadlineFunId: FunOrVarId = NormalFunOrVarId("readLine")

  // licorne.collections
  val licorneCollectionsPkgPrefix: List[String] = licornePkgPrefix :+ "collections"

  // licorne.closures
  val licorneClosuresPkgPrefix: List[String] = licornePkgPrefix :+ "closures"
  val closureTypeId: TypeIdentifier = TypeIdentifier(licorneClosuresPkgPrefix, "Closure")
  val heapVarTypeId: TypeIdentifier = TypeIdentifier(licorneClosuresPkgPrefix, "HeapVar")
  val heapVarGetFunId: FunOrVarId = NormalFunOrVarId("get")
  val heapVarSetFunId: FunOrVarId = NormalFunOrVarId("set")

  // licorne.effects
  val licorneEffectsPkgPrefix: List[String] = licornePkgPrefix :+ "effects"
  val handlerEndSignalTypeId: TypeIdentifier = TypeIdentifier(licorneEffectsPkgPrefix, "HandlerEndSignal")
  val handlerResultValueAccessorFunId: FunOrVarId = NormalFunOrVarId("resultValue")
  val handlerDisambiguatorFunId: FunOrVarId = NormalFunOrVarId("disambiguator")
  
  val equalsFunId: FunOrVarId = NormalFunOrVarId("equals")
  val hashCodeFunId: FunOrVarId = NormalFunOrVarId("hashCode")
  val toStringFunId: FunOrVarId = NormalFunOrVarId("toString")

  val automaticFuncImports: Iterable[(FunOrVarId, (TypeIdentifier, FunOrVarId))] = List(
    consolePrintFunId -> (consoleTypeId, consolePrintFunId),
    consolePrintlnFunId -> (consoleTypeId, consolePrintlnFunId),
    consoleReadlineFunId -> (consoleTypeId, consoleReadlineFunId),
    stringificationFunId -> (stringsTypeId, stringificationFunId),
    assertFunId -> (assertionsTypeId, assertFunId),
    requireFunId -> (assertionsTypeId, requireFunId)
  )

}
