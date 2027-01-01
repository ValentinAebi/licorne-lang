package compiler.backend

import compiler.backend.Boxing.{boxDesc, unboxDesc}
import compiler.backend.Erasure.getRuntimeType
import compiler.backend.RuntimeTypes.*
import compiler.gennames.FileExtensions
import compiler.identifiers.{ConstructorFunId, FunOrVarId, TypeIdentifier}
import compiler.ircornegen.ClosuresNamer
import compiler.irs.ircorne.Formulas.*
import compiler.irs.ircorne.IRcorne.*
import compiler.irs.ircorne.{Formulas, IRcorne, SourceLevelFormulaPrinter}
import compiler.lang
import compiler.lang.*
import compiler.lang.TypeVisibility.{FilePrivate, PkgPrivate}
import compiler.lang.Types.PrimitiveType.{AnyType, NothingType, NullType, UnitType}
import compiler.lang.Types.{NamedType, NullableType, Type}
import compiler.pipeline.CompilationStep.CodeGen
import compiler.pipeline.{CompilationStep, CompilerStep}
import compiler.program.Program
import compiler.stdlib.StdLib
import compiler.stdlib.StdLib.*
import compiler.typing.contexts.{DealiasingContext, ResolutionContext, TypeParamsContext}
import compiler.typing.{OverridesStore, SubtypingInfo}
import compiler.util.toJavaUtilList
import compiler.valuesconversion.GlobalValuesContext

import java.lang.classfile.*
import java.lang.classfile.ClassFile.ClassHierarchyResolverOption
import java.lang.classfile.TypeKind.*
import java.lang.classfile.attribute.SourceFileAttribute
import java.lang.constant.ConstantDescs.*
import java.lang.constant.{ClassDesc, MethodTypeDesc}
import java.nio.file.{Files, Path}
import java.{lang, util}
import scala.collection.immutable.SeqMap
import scala.collection.mutable

// TODO make sure that main functions have input type Array[String] (or possibly take no argument)
final class Backend(
                     outputDirectoryPath: Path,
                     disableOverflowChecks: Boolean,
                     closuresNamer: ClosuresNamer,
                     overridesStore: OverridesStore
                   ) extends CompilerStep[(Program, SubtypingInfo), List[String]] {

  private given CompilationStep = CodeGen

  // TODO see if lower JVM versions can be supported
  private val javaVersionCode = (ClassFile.JAVA_25_VERSION, 0)

  private val objectInstanceFieldName = "INSTANCE"
  private val mainFuncName = "main"
  private val licorneCoreStringInternalName = "licorne/core/String"

  private val unreachablePathMessage = "Licorne: UNREACHABLE PATH ERROR\n" +
    "This path has been marked unreachable by the Licorne compiler. This code should never be executed.\n" +
    "If this message appears as an AssertionError thrown during program execution, this means that the compiler made an error and the code is corrupted (or that reflection has been used)."

  private val nullUnboxingMessage = "tried to unbox null"

  private val objectsInternalName = "java/util/Objects"
  private val stringBuilderInternalName = "java/lang/StringBuilder"
  private val assertionErrorInternalName = "java/lang/AssertionError"
  private val assertionErrorConstrDesc = MethodTypeDesc.of(CD_void, CD_Object)
  private val heapVarDesc = ClassDesc.of(heapVarTypeId.stringId)
  private val assertionErrorDesc = ClassDesc.ofInternalName(assertionErrorInternalName)
  private val closureFunName = "run"

  private val javaLangMathDesc = ClassDesc.ofInternalName("java/lang/Math")

  override def apply(input: (Program, SubtypingInfo)): List[String] = {
    val (program, subtypingInfo) = input

    given Program = program

    given DealiasingContext = DealiasingContext(program.typeAliases)

    given SimplifiedSubtypingContext = SimplifiedSubtypingContext(subtypingInfo.subtypingGraph)

    given ResolutionContext = ResolutionContext(program)(using CodeGen)

    given classHierarchyResolver: ClassHierarchyResolver = mkClassHierarchyResolver(subtypingInfo)

    val mainClasses = mutable.LinkedHashSet.empty[String]
    for (tSig <- program.runtimeSignatures) {
      if (tSig.functions.exists(_._2.isMain)) {
        mainClasses.add(tSig.id.stringIdWithPostfixSep("$"))
      }
      generateTypeDecl(tSig, program)
    }
    mainClasses.toList
  }

  private def generateTypeDecl(tSig: RuntimeTypeSignature, program: Program)
                              (using DealiasingContext, SimplifiedSubtypingContext, ResolutionContext, ClassHierarchyResolver): Unit = {
    val tid = tSig.id
    val path = mkPathToClass(tid)
    Files.createDirectories(path.getParent)
    ClassFile.of(ClassHierarchyResolverOption.of(summon[ClassHierarchyResolver])).buildTo(
      path,
      ClassDesc.of(tid.stringIdWithPostfixSep("$")),
      cb => {
        val (majorVersion, minorVersion) = javaVersionCode
        var flags = 0
        tSig.visibility match {
          case FilePrivate => ()
          case PkgPrivate(pkgPrefix) if pkgPrefix == tSig.id.prefixes => ()
          case _ =>
            flags |= ClassFile.ACC_PUBLIC
        }
        if (tSig.isInstanceOf[AbstractTypeSig]) {
          flags |= ClassFile.ACC_INTERFACE | ClassFile.ACC_ABSTRACT
        } else {
          flags |= ClassFile.ACC_FINAL
        }
        tSig.declPosOpt.foreach { declPos =>
          cb.`with`(SourceFileAttribute.of(declPos.srcCodeProviderName))
        }
        cb.withFlags(flags)
        cb.withVersion(majorVersion, minorVersion)

        given TypeParamsContext = TypeParamsContext(tSig.typeParams)

        tSig match {
          case tSig: ObjectSignature =>
            generateInstanceFieldAndInitializer(tSig, cb)
          case _ => ()
        }
        tSig match {
          case tSig: ObjectSignature =>
            generateObjectConstructor(tSig, cb)
          case tSig: UserInstantiableTypeSig if tSig.sigName != arrayTypeId =>
            val fieldsInit = program.fieldInitializers.getOrElse(tSig.id, Map.empty)
            generateConstructorForUserInstantiableType(tSig, fieldsInit, cb)(using summon[DealiasingContext], program.globalValuesContext)
          case _ => ()
        }
        generateFields(tid, tSig.fields.values, cb)
        if (tSig.sigName.isCompanionObject) {
          if (tSig.sigName.asNonCompanionId != arrayTypeId) {
            generateAutoConstructorFunctions(tSig.asInstanceOf[ObjectSignature], program.fieldInitializers.getOrElse(tSig.sigName.asNonCompanionId, Map.empty), cb)(using program.globalValuesContext)
          }
        } else {
          generateFunctions(tSig, cb)(using program)
        }
        tSig match {
          case DataclassSignature(id, typeParams, constructorParams, functions, directSupertypes, visibility, sigScope, declPosOpt) =>
            if (!functions.contains(FunctionDescriptor(equalsFunId, 1))) {
              generateDefaultEquals(id, constructorParams, cb)
            }
            if (!functions.contains(FunctionDescriptor(hashCodeFunId, 0))) {
              generateDefaultHashcode(id, constructorParams, cb)
            }
            if (!functions.contains(FunctionDescriptor(toStringFunId, 0))) {
              generateDefaultToString(id, constructorParams, cb)
            }
          case _ => ()
        }
        if (tSig.id == StdLib.handlerEndSignalTypeId) {
          cb.withSuperclass(CD_Throwable)
        }
        generateInterfacesList(tSig.directSupertypes.map(_.typeName), cb)
      }
    )
  }

  private def mkClassHierarchyResolver(subtypingInfo: SubtypingInfo)(using dealiasingCtx: DealiasingContext, resolCtx: ResolutionContext): ClassHierarchyResolver = {

    given TypeParamsContext = TypeParamsContext.empty

    val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
    val interfaces = util.ArrayList[ClassDesc]()
    val superClasses = util.HashMap[ClassDesc, ClassDesc]()
    for ((tid, superClassesMap) <- subtypingInfo.flattenedSupertypesSubstitutions) {
      val tDesc = tConv.descriptorFor(tid)
      val tSig = resolCtx.resolveTypeSigAs[RuntimeTypeSignature](tid).get
      if (tSig.isInstanceOf[AbstractTypeSig]) {
        interfaces.add(tDesc)
      }
      for ((superTid, _) <- superClassesMap) {
        superClasses.put(tDesc, tConv.descriptorFor(superTid))
      }
    }
    val closureTypeDesc = ClassDesc.of(StdLib.closureTypeId.stringId)
    interfaces.add(closureTypeDesc)
    for (closure <- closuresNamer.closures) {
      superClasses.put(ClassDesc.of(closure.stringId), closureTypeDesc)
    }
    ClassHierarchyResolver.of(interfaces, superClasses)
      .orElse(ClassHierarchyResolver.defaultResolver())
      .cached()
  }

  private def generateInstanceFieldAndInitializer(objSig: ObjectSignature, cb: ClassBuilder)(using TypeParamsContext, DealiasingContext): Unit = {
    val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
    val tid = objSig.id
    val tDesc = tConv.descriptorFor(tid)
    cb.withField(objectInstanceFieldName, tDesc, ClassFile.ACC_PUBLIC | ClassFile.ACC_STATIC | ClassFile.ACC_FINAL)
    cb.withMethod(CLASS_INIT_NAME, MethodTypeDesc.of(CD_void), ClassFile.ACC_PUBLIC | ClassFile.ACC_STATIC, mb => mb.withCode(cb => {
      cb.new_(tDesc)
      cb.dup()
      cb.invokespecial(tDesc, INIT_NAME, MethodTypeDesc.of(CD_void))
      cb.putstatic(tDesc, objectInstanceFieldName, tDesc)
      cb.return_()
    }))
  }

  private def generateInterfacesList(interfaces: Iterable[TypeIdentifier], cb: ClassBuilder)(using TypeParamsContext, DealiasingContext): Unit = {
    val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
    cb.withInterfaceSymbols(interfaces.map(tConv.descriptorFor).toJavaUtilList)
  }

  private def generateFields(ownerId: TypeIdentifier, fields: Iterable[Field], cb: ClassBuilder)
                            (using TypeParamsContext, DealiasingContext): Unit = {
    // we ignore accessors: the IR generator already added them to the list of functions
    val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
    for (fld <- fields) {
      var flags = ClassFile.ACC_PRIVATE
      if (fld.isStable) {
        flags |= ClassFile.ACC_FINAL
      }
      cb.withField(fld.id.stringId, tConv.descriptorFor(fld.tpe), flags)
    }
  }

  private def generateObjectConstructor(objSig: ObjectSignature, cb: ClassBuilder)(using DealiasingContext): Unit = {
    cb.withMethod(INIT_NAME, MethodTypeDesc.of(CD_void), ClassFile.ACC_PRIVATE, mb => mb.withCode(cb => {
      cb.aload(cb.receiverSlot())
      cb.invokespecial(CD_Object, INIT_NAME, MethodTypeDesc.of(CD_void))
      cb.return_()
    }))
  }

  private def generateAutoConstructorFunctions(objSig: ObjectSignature, constructorFieldsInit: Map[FunOrVarId, (Iterable[RealInstr], IdValue)], cb: ClassBuilder)
                                              (using globalValsCtx: GlobalValuesContext, tpCtx: TypeParamsContext, dealiasingCtx: DealiasingContext, resolCtx: ResolutionContext, subtypingCtx: SimplifiedSubtypingContext, classHierarchyResolver: ClassHierarchyResolver): Unit = {
    require(objSig.id.isCompanionObject)
    val instantiatedTypeSig = resolCtx.resolveTypeSigAs[UserInstantiableTypeSig](objSig.id.copy(isCompanionObject = false)).get

    for ((_, constructorSig) <- objSig.functions) {
      assert(constructorSig.sigName == ConstructorFunId, s"unexpected: ${constructorSig.sigName}")
      cb.withMethod(ConstructorFunId.stringId, mkFunDesc(constructorSig), ClassFile.ACC_PUBLIC, mb => mb.withCode { cb =>

        given funGenCtx: FunctionGenerationContext = FunctionGenerationContext(globalValsCtx, TypeParamsContext(constructorSig.typeParams), isSyntheticAccessor = false, objSig.sigName, constructorSig.retType, closureInfoOpt = None)

        val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
        val desc = tConv.descriptorFor(instantiatedTypeSig.sigName)
        cb.new_(desc)
        cb.dup()
        allocateAndDeclare(constructorSig.receiverVal, cb, instantiatedTypeSig.sigScope)
        val (constructorParams, defaultedParams) = instantiatedTypeSig.constructorParams.values.splitAt(constructorSig.paramsWithoutThis.size)
        for (cp <- constructorParams) {
          val paramSlotIdx = allocateAndDeclare(cp.value, cb, instantiatedTypeSig.sigScope)
          cb.loadLocal(tConv.kindFor(cp.tpe), paramSlotIdx)
        }
        for (cp <- defaultedParams) {
          val (initInstr, initResVal) = constructorFieldsInit.apply(cp.id)
          for (instr <- initInstr) {
            generateInstr(instr, cb, instantiatedTypeSig.sigScope)
          }
          val constrParamTypeKind = tConv.kindFor(cp.tpe)
          cb.loadLocal(constrParamTypeKind, funGenCtx.getOrAllocSlot(tConv.kindFor(cp.tpe), initResVal))
        }
        cb.invokespecial(desc, INIT_NAME, mkConstrDesc(instantiatedTypeSig))
        cb.areturn()
      })
    }
  }

  private def generateConstructorForUserInstantiableType(tSig: UserInstantiableTypeSig, fieldsInit: Map[FunOrVarId, (initInstr: Iterable[RealInstr], resVal: IdValue)], cb: ClassBuilder)
                                                        (using DealiasingContext, GlobalValuesContext, ResolutionContext, SimplifiedSubtypingContext, ClassHierarchyResolver): Unit = {
    given tpCtx: TypeParamsContext = TypeParamsContext(tSig.typeParams)

    given funGenCtx: FunctionGenerationContext = FunctionGenerationContext(summon[GlobalValuesContext], tpCtx, isSyntheticAccessor = false, tSig.sigName, UnitType, closureInfoOpt = None)

    val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
    val tDesc = tConv.descriptorFor(tSig.id)
    val sigScope = tSig.sigScope
    cb.withMethod(INIT_NAME, mkConstrDesc(tSig), ClassFile.ACC_PUBLIC, mb => mb.withCode(cb => {
      allocateAndDeclare(sigScope.getLocalValuesContextUnsafe.getThisValue.get.asInstanceOf[NamedIdValue], cb, sigScope)
      cb.aload(cb.receiverSlot())
      val superClassDesc = if tSig.id == StdLib.handlerEndSignalTypeId then CD_Throwable else CD_Object
      cb.invokespecial(superClassDesc, INIT_NAME, MethodTypeDesc.of(CD_void))
      for ((paramId, param) <- tSig.constructorParams) yield {
        allocateAndDeclare(param.value, cb, sigScope)
        param match {
          case param: Field =>
            cb.aload(0)
            genValueLoad(param.value, sigScope, cb)
            val fldTypeDesc = tConv.descriptorFor(param.tpe)
            cb.putfield(tDesc, param.id.stringId, fldTypeDesc)
          case _: NonFieldConstructorParam => ()
        }
      }
      for ((fldId, fld) <- tSig.encapsulatedFields) {
        val (instructions, resVal) = fieldsInit.apply(fldId)
        for (instr <- instructions) {
          generateInstr(instr, cb, sigScope)
        }
        cb.aload(0)
        genValueLoad(resVal, sigScope, cb)
        val fldTypeDesc = tConv.descriptorFor(fld.tpe)
        cb.putfield(tDesc, fldId.stringId, fldTypeDesc)
      }
      cb.return_()
    }))
  }

  private def generateFunctions(ownerTypeSig: RuntimeTypeSignature, cb: ClassBuilder)
                               (using program: Program, dealiasingCtx: DealiasingContext,
                                simplifiedSubtypingCtx: SimplifiedSubtypingContext, resolCtx: ResolutionContext,
                                classHierarchyResolver: ClassHierarchyResolver): Unit = {
    given GlobalValuesContext = program.globalValuesContext

    val ownerId = ownerTypeSig.id
    val functions = ownerTypeSig.functions.values
    for (funSig <- functions if !StdLibFunctions.isExcludedFunc(funSig)) {
      val bodyOpt = program.functions.apply(ownerId, funSig.descriptor).bodyOpt
      generateFunc(funSig, bodyOpt, ownerTypeSig, cb)
      if (funSig.isMain) {
        generateMainFunc(ownerId, funSig, cb)
      }
    }
  }

  private def generateMainFunc(ownerId: TypeIdentifier, mainFunSig: FunctionSignature, cb: ClassBuilder)
                              (using ResolutionContext, DealiasingContext): Unit = {
    given TypeParamsContext = TypeParamsContext.empty

    val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
    val ownerTypeDesc = tConv.descriptorFor(ownerId)
    cb.withMethod(mainFuncName, MethodTypeDesc.of(CD_void, CD_String.arrayType()), ClassFile.ACC_PUBLIC | ClassFile.ACC_STATIC, mb => mb.withCode(cb => {
      cb.getstatic(ownerTypeDesc, objectInstanceFieldName, ownerTypeDesc)
      if (mainFunSig.paramsWithoutThis.nonEmpty) {
        // this has to be an array of Strings
        cb.aload(0)
      }
      cb.invokevirtual(ownerTypeDesc, "$" + mainFunSig.functionName.stringId, mkFunDesc(mainFunSig))
      cb.return_()
    }))
  }

  private def generateFunc(funSig: FunctionSignature, bodyOpt: Option[IRcorne.Scope], ownerSig: TypeSignature, cb: ClassBuilder)
                          (using DealiasingContext, SimplifiedSubtypingContext, GlobalValuesContext, ResolutionContext, ClassHierarchyResolver): Unit = {
    given tpCtx: TypeParamsContext = TypeParamsContext(ownerSig.typeParams ++ funSig.typeParams)

    val isStaticFunc =
      StdLib.hasReceiver(stringTypeId)(funSig) && StdLibFunctions.stringFuncRedirectFor(funSig).isEmpty
        || StdLib.hasReceiver(arrayTypeId)(funSig)
    val funDesc = mkFunDesc(funSig, extractParams = if isStaticFunc then _.paramsInclThis else _.paramsWithoutThis)
    // methods are public so that closures can access them
    var flags = ClassFile.ACC_PUBLIC
    if (funSig.overridability == Overridability.Abstract) {
      flags |= ClassFile.ACC_ABSTRACT
    }
    if (isStaticFunc) {
      flags |= ClassFile.ACC_STATIC
    }
    val funName = if funSig.isMain then "$" + funSig.functionName.stringId else funSig.functionName.stringId
    cb.withMethod(funName, funDesc, flags, mb => {
      StdLibFunctions.intrinsicFor(funSig) match {
        case Some(genIntrinsicFunc) =>
          genIntrinsicFunc(mb)
        case None =>
          bodyOpt.foreach { body =>
            mb.withCode(cb => {

              given funGenCtx: FunctionGenerationContext = FunctionGenerationContext(summon[GlobalValuesContext], tpCtx, funSig.isSyntheticAccessor, funSig.ownerName, funSig.retType, closureInfoOpt = None)

              for ((idVal, tpe) <- funSig.paramsInclThis) {
                allocateAndDeclare(idVal, cb, body)
              }
              generateScope(body, cb)
              if (!body.hasExited) {
                cb.return_()
              }
            })
          }
      }
    })

    if (!isStaticFunc) {
      val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
      val bridgeDescriptors = overridesStore.getFunctionsOverriddenBy(funSig).map(mkFunDesc(_)).toList.distinct.filter(_ != funDesc)
      for (bridgeDesc <- bridgeDescriptors) {
        cb.withMethod(funName, bridgeDesc, flags, mb => {
          bodyOpt.foreach { body =>
            mb.withCode(cb => {

              given funGenCtx: FunctionGenerationContext = FunctionGenerationContext(summon[GlobalValuesContext], tpCtx, funSig.isSyntheticAccessor, funSig.ownerName, funSig.retType, closureInfoOpt = None)

              cb.aload(0)
              var paramSlotIdx = 1
              for ((bridgeParamDesc, funParamDesc) <- bridgeDesc.parameterArray().zip(funDesc.parameterArray())) {
                val paramKind = descToKind(bridgeParamDesc)
                cb.loadLocal(paramKind, paramSlotIdx)
                handleBoxing(funParamDesc, bridgeParamDesc, cb)
                paramSlotIdx += paramKind.slotSize()
              }
              cb.invokevirtual(tConv.descriptorFor(funSig.ownerName), funSig.functionName.stringId, funDesc)
              handleBoxing(bridgeDesc.returnType(), funDesc.returnType(), cb)
              cb.return_(descToKind(bridgeDesc.returnType()))
            })
          }
        })
      }
    }
  }

  private def generateDefaultEquals(classId: TypeIdentifier, fields: SeqMap[FunOrVarId, Field.StableField], classBuilder: ClassBuilder)(using TypeParamsContext, DealiasingContext, SimplifiedSubtypingContext): Unit = {
    classBuilder.withMethod(equalsFunId.stringId, MethodTypeDesc.of(CD_boolean, CD_Object), ClassFile.ACC_PUBLIC, mb => mb.withCode(cb => {
      val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
      val objectsClassDesc = ClassDesc.ofInternalName(objectsInternalName)
      val ownerDesc = tConv.descriptorFor(classId)
      val correctTypeLabel = cb.newLabel()
      cb.aload(1)
      cb.instanceOf(ownerDesc)
      cb.ifne(correctTypeLabel)
      cb.iconst_0()
      cb.ireturn()
      cb.labelBinding(correctTypeLabel)
      cb.aload(1)
      cb.checkcast(ownerDesc)
      cb.astore(1)
      for ((_, fld) <- fields) {
        val fldTypeDesc = tConv.descriptorFor(fld.tpe)
        // TODO can be optimized for primitive types
        cb.aload(0)
        cb.getfield(ownerDesc, fld.id.stringId, fldTypeDesc)
        ensureAssignable(NullableType(AnyType), fld.tpe, cb)
        cb.aload(1)
        cb.getfield(ownerDesc, fld.id.stringId, fldTypeDesc)
        ensureAssignable(NullableType(AnyType), fld.tpe, cb)
        cb.invokestatic(objectsClassDesc, equalsFunId.stringId, MethodTypeDesc.of(CD_boolean, CD_Object, CD_Object))
        val continueLabel = cb.newLabel()
        cb.ifne(continueLabel)
        cb.iconst_0()
        cb.ireturn()
        cb.labelBinding(continueLabel)
      }
      cb.iconst_1()
      cb.ireturn()
    }))
  }

  private def generateDefaultHashcode(classId: TypeIdentifier, fields: SeqMap[FunOrVarId, Field.StableField], classBuilder: ClassBuilder)(using TypeParamsContext, DealiasingContext, SimplifiedSubtypingContext): Unit = {
    classBuilder.withMethod(hashCodeFunId.stringId, MethodTypeDesc.of(CD_int), ClassFile.ACC_PUBLIC, mb => mb.withCode(cb => {
      val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
      val ownerDesc = tConv.descriptorFor(classId)
      cb.loadConstant(fields.size)
      cb.anewarray(CD_Object)
      var arrayIdx = 0
      for ((_, fld) <- fields) {
        val fldTypeDesc = tConv.descriptorFor(fld.tpe)
        cb.dup()
        cb.loadConstant(arrayIdx)
        cb.aload(0)
        cb.getfield(ownerDesc, fld.id.stringId, fldTypeDesc)
        ensureAssignable(NullableType(AnyType), fld.tpe, cb)
        cb.aastore()
        arrayIdx += 1
      }
      cb.invokestatic(ClassDesc.ofInternalName(objectsInternalName), "hash", MethodTypeDesc.of(CD_int, CD_Object.arrayType()))
      cb.ireturn()
    }))
  }

  private def generateDefaultToString(classId: TypeIdentifier, fields: SeqMap[FunOrVarId, Field.StableField], classBuilder: ClassBuilder)(using TypeParamsContext, DealiasingContext, SimplifiedSubtypingContext): Unit = {
    classBuilder.withMethod(toStringFunId.stringId, MethodTypeDesc.of(CD_String), ClassFile.ACC_PUBLIC, mb => mb.withCode(cb => {
      val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
      val ownerDesc = tConv.descriptorFor(classId)
      val stringBuilderDesc = ClassDesc.ofInternalName(stringBuilderInternalName)

      def mkAddToStringBuilder(pushArg: => Unit): Unit = {
        cb.aload(1)
        pushArg
        cb.invokevirtual(stringBuilderDesc, "append", MethodTypeDesc.of(stringBuilderDesc, CD_String))
        cb.pop()
      }

      def mkPushConstant(str: String): Unit =
        mkAddToStringBuilder {
          cb.ldc(cb.constantPool().stringEntry(str))
        }

      cb.new_(stringBuilderDesc)
      cb.dup()
      cb.invokespecial(stringBuilderDesc, INIT_NAME, MethodTypeDesc.of(CD_void))
      cb.astore(1)
      mkPushConstant(s"${classId.nonPrefixedId}(")

      var first = true
      for ((_, fld) <- fields) {
        mkPushConstant((if first then "" else ", ") ++ s"${fld.id}=")
        mkAddToStringBuilder {
          cb.aload(0)
          val fldTypeDesc = tConv.descriptorFor(fld.tpe)
          cb.getfield(ownerDesc, fld.id.stringId, fldTypeDesc)
          handleBoxing(CD_Object, fldTypeDesc, cb)
          cb.invokevirtual(CD_Object, toStringFunId.stringId, MethodTypeDesc.of(CD_String))
        }
        first = false
      }
      mkPushConstant(")")
      cb.aload(1)
      cb.invokevirtual(stringBuilderDesc, "toString", MethodTypeDesc.of(CD_String))
      cb.areturn()
    }))
  }

  private def mkFunDesc(funSig: FunctionSignature, extractParams: FunctionSignature => Iterable[(NamedIdValue, Type)] = _.paramsWithoutThis)
                       (using tpCtx: TypeParamsContext, resolCtx: ResolutionContext, dealiasingCtx: DealiasingContext): MethodTypeDesc = {
    val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
    val tSig = resolCtx.resolveTypeSigAs[RuntimeTypeSignature](funSig.receiverType.asInstanceOf[NamedType].typeName).get
    val subst = (tSig.typeParams ++ funSig.typeParams).map(tp => tp.tid -> tp.upperBoundOpt.getOrElse(NullableType(AnyType))).toMap
    MethodTypeDesc.of(tConv.descriptorFor(funSig.retType.substitute(subst, Map.empty)),
      extractParams(funSig).map((_, tpe) => tConv.descriptorFor(tpe.substitute(subst, Map.empty))).toJavaUtilList)
  }

  private def mkConstrDesc(tSig: UserInstantiableTypeSig)(using DealiasingContext): MethodTypeDesc = {
    val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
    MethodTypeDesc.of(CD_void, tSig.constructorParams.values.map(f => tConv.descriptorFor(f.tpe)(using TypeParamsContext(tSig.typeParams))).toArray *)
  }

  private def mkPathToClass(typeId: TypeIdentifier): Path = {
    typeId.prefixes
      .foldLeft(outputDirectoryPath)(_.resolve(_))
      .resolve(typeId.nonPrefixedIdWithPostfixSep("$") + FileExtensions.dot(_.clazz))
  }

  private def generateScope(scope: IRcorne.Scope, cb: CodeBuilder)
                           (using funGenCtx: FunctionGenerationContext, dealiasingCtx: DealiasingContext,
                            simplifiedSubtypingCtx: SimplifiedSubtypingContext, resolCtx: ResolutionContext,
                            globalValsCtx: GlobalValuesContext, classHierarchyResolver: ClassHierarchyResolver): Unit = {
    scope.writeInstrIndices()
    try {
      for (instr <- scope.instructions) {
        funGenCtx.onNewLineNumber(instr.getPosition) { l =>
          cb.lineNumber(l)
        }
        generateInstr(instr, cb, scope)
      }
    } catch {
      case TerminateScopeSignal => ()
    }
  }

  private def generateInstr(instr: IRcorne.Instr, cb: CodeBuilder, currScope: IRcorne.Scope)
                           (using funGenCtx: FunctionGenerationContext, dealiasingCtx: DealiasingContext,
                            simplifiedSubtypingCtx: SimplifiedSubtypingContext, resolCtx: ResolutionContext,
                            globalValsCtx: GlobalValuesContext, classHierarchyResolver: ClassHierarchyResolver): Unit = {
    given TypeParamsContext = funGenCtx.typeParamsCtx

    instr match {

      case scope: IRcorne.Scope => generateScope(scope, cb)

      case IRcorne.Loop(cond, condEvalResultVal, body, variables) =>
        // FIXME tests for on jump value move mechanism
        for (loopVarData@LoopVarData(varId, beforeLoopVal, inCondVal, bodyLastVal, varDefScope) <- variables) {
          val beforeLoopValTypeKind = typeKindOf(beforeLoopVal, currScope)
          val inCondValTypeKind = typeKindOf(inCondVal, currScope)
          val bodyLastValTypeKind = typeKindOf(bodyLastVal, body)
          if (inCondValTypeKind == beforeLoopValTypeKind) {
            funGenCtx.coalesce(beforeLoopVal, inCondVal)
          } else {
            allocateAndDeclare(inCondVal, cb, currScope)
          }
          if (bodyLastValTypeKind == inCondValTypeKind) {
            funGenCtx.coalesce(inCondVal, bodyLastVal)
          } else {
            allocateAndDeclare(bodyLastVal, cb, currScope)
          }
        }
        for (LoopVarData(varId, beforeLoopVal, inCondVal, bodyLastVal, varDefScope) <- variables) {
          genValueMove(inCondVal, beforeLoopVal, currScope, cb)
        }
        val beforeCondLabel = cb.newBoundLabel()
        val afterLoopLabel = cb.newLabel()
        generateScope(cond, cb)
        genValueLoad(condEvalResultVal, currScope, cb)
        cb.ifeq(afterLoopLabel)
        generateScope(body, cb)
        for (LoopVarData(varId, beforeLoopVal, condVal, bodyLastVal, varDefScope) <- variables) {
          genValueMove(condVal, bodyLastVal, body, cb)
        }
        cb.goto_(beforeCondLabel)
        cb.labelBinding(afterLoopLabel)

      case IRcorne.Disjunction(condEvalResultVal, thenBr, elseBr, variables) =>
        for (varData@DisjunctionVarData(varIdOpt, afterThenVal, afterElseVal, joinedVal) <- variables) {
          val afterThenValTypeKind = typeKindOf(afterThenVal, thenBr)
          val afterElseValTypeKind = typeKindOf(afterElseVal, elseBr)
          val joinedValTypeKind = typeKindOf(joinedVal, currScope)
          if (!funGenCtx.hasSlotFor(joinedVal) && joinedValTypeKind == afterThenValTypeKind && funGenCtx.hasSlotFor(afterThenVal)) {
            funGenCtx.coalesce(afterThenVal, joinedVal)
          } else if (!funGenCtx.hasSlotFor(joinedVal) && joinedValTypeKind == afterElseValTypeKind && funGenCtx.hasSlotFor(afterElseVal)) {
            funGenCtx.coalesce(afterElseVal, joinedVal)
          }
          allocateAndDeclareIfNew(joinedVal, currScope, cb)
          if (!funGenCtx.hasSlotFor(afterThenVal) && afterThenValTypeKind == joinedValTypeKind) {
            funGenCtx.coalesce(joinedVal, afterThenVal)
          } else if (!funGenCtx.hasSlotFor(afterElseVal) && afterElseValTypeKind == joinedValTypeKind) {
            funGenCtx.coalesce(joinedVal, afterElseVal)
          }
          allocateAndDeclareIfNew(afterThenVal, thenBr, cb)
          allocateAndDeclareIfNew(afterElseVal, elseBr, cb)
        }
        val elseBrLabel = cb.newLabel()
        val afterDisjLabel = cb.newLabel()
        genValueLoad(condEvalResultVal, currScope, cb)
        cb.ifeq(elseBrLabel)
        generateScope(thenBr, cb)
        for (varData@DisjunctionVarData(varIdOpt, afterThenVal, afterElseVal, joinedVal) <- variables if thenBr.hasNonNothingTypeFor(afterThenVal) && elseBr.hasNonNothingTypeFor(afterElseVal)) {
          genValueMove(joinedVal, afterThenVal, thenBr, cb)
        }
        cb.goto_(afterDisjLabel)
        cb.labelBinding(elseBrLabel)
        generateScope(elseBr, cb)
        for (varData@DisjunctionVarData(varIdOpt, afterThenVal, afterElseVal, joinedVal) <- variables if thenBr.hasNonNothingTypeFor(afterThenVal) && elseBr.hasNonNothingTypeFor(afterElseVal)) {
          genValueMove(joinedVal, afterElseVal, elseBr, cb)
        }
        cb.labelBinding(afterDisjLabel)
        cb.nop()

      case twh@IRcorne.TryWithHandler(assigned, capability, body, effectId, typeArgs, args, handler, bodyRes, handlerRes, variables, handlerName) =>
        val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
        val handlerEndSignalDesc = tConv.descriptorFor(StdLib.handlerEndSignalTypeId)
        val handlerSig = resolCtx.resolveEffect(effectId).get
        val handlerParams = args.zip(handlerSig.params.values.map(_._1))
        val freeVals = computeFreeVals(handler, handlerParams, currScope)
        val retThrow = Return(handlerRes)
        twh.getAstNodeOpt.foreach(retThrow.setAstNode)
        handler.instructions.addOne(retThrow)
        val closureClassDesc = generateClosureClass(handlerName, handlerParams, handler, freeVals, funGenCtx.rootEnclosingTypeName, closureIsHandler = true)
        for (tvd@TryVarData(varId, reaching, joinedVal) <- variables) {
          val (alreadyKnownVals, unknownVals) = (joinedVal :: reaching.map(_._1)).partition(funGenCtx.hasSlotFor)
          assert(alreadyKnownVals.size <= 1, s"slot conflict for variable $varId")
          alreadyKnownVals.headOption match {
            case Some(alreadyKnownVal) =>
              for (uv <- unknownVals) {
                funGenCtx.coalesce(alreadyKnownVal, uv)
              }
            case None =>
              val joinedKind = tConv.kindFor(dealiasedTypeOf(joinedVal, currScope))
              val slot = funGenCtx.allocateSlot(joinedKind, joinedVal)
              for ((rv, _) <- reaching) {
                funGenCtx.coalesce(joinedVal, rv)
              }
          }
        }
        cb.trying(cb => {
          instantiateAndInitializeClosure(closureClassDesc, freeVals, currScope, cb)
          genValueStore(capability, body, cb)
          generateScope(body, cb)
          genValueLoad(bodyRes, currScope, cb)
          ensureAssignable(dealiasedTypeOf(assigned, currScope), dealiasedTypeOf(bodyRes, body), cb)
          genValueStore(assigned, currScope, cb)
        }, _.catching(handlerEndSignalDesc, cb => {
          cb.dup()
          cb.invokevirtual(handlerEndSignalDesc, StdLib.handlerDisambiguatorFunId.stringId, MethodTypeDesc.of(CD_String))
          cb.ldc(cb.constantPool().stringEntry(handlerName.stringId))
          cb.invokevirtual(CD_String, equalsFunId.stringId, MethodTypeDesc.of(CD_boolean, CD_Object))
          val correctCodeLabel = cb.newLabel()
          cb.ifne(correctCodeLabel)
          cb.athrow()
          cb.labelBinding(correctCodeLabel)
          cb.invokevirtual(handlerEndSignalDesc, StdLib.handlerResultValueAccessorFunId.stringId, MethodTypeDesc.of(CD_Object))
          ensureAssignable(dealiasedTypeOf(assigned, currScope), NullableType(AnyType), cb)
          genValueStore(assigned, currScope, cb)
        }))

      case IRcorne.StaticTypeAssert(value, tpe) => ()

      case IRcorne.AssignVal(assigned, src) =>
        genValueMove(assigned, src, currScope, cb)

      case IRcorne.AssignIntConst(assigned, src) =>
        cb.loadConstant(src)
        genValueStore(assigned, currScope, cb)

      case IRcorne.AssignDoubleConst(assigned, src) =>
        cb.loadConstant(src)
        genValueStore(assigned, currScope, cb)

      case IRcorne.AssignBoolConst(assigned, src) =>
        val srcAsInt = if src then 1 else 0
        cb.loadConstant(srcAsInt)
        genValueStore(assigned, currScope, cb)

      case IRcorne.AssignCharConst(assigned, src) =>
        cb.loadConstant(src)
        genValueStore(assigned, currScope, cb)

      case IRcorne.AssignStringConst(assigned, src) =>
        val cstEntry = cb.constantPool().stringEntry(src)
        cb.ldc(cstEntry)
        genValueStore(assigned, currScope, cb)

      case IRcorne.MkArrayLiteral(assigned, elements) =>
        val nonBoxingTypeConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
        val boxingTypeConv = BoxingTypesConverter.fromAmbientDealiasingCtx
        val NamedType(StdLib.arrayTypeId, List(elemType), Nil) = currScope.typeOfNoSmartcast(assigned).get.baseType: @unchecked
        cb.loadConstant(elements.size)
        val boxedElemDesc = boxingTypeConv.descriptorFor(elemType)
        cb.anewarray(boxedElemDesc)
        val elemTypeIsPrimitive = nonBoxingTypeConv.descriptorFor(elemType).isPrimitive
        var arrayIdx = 0
        for (elem <- elements) {
          cb.dup()
          cb.loadConstant(arrayIdx)
          genValueLoad(elem, currScope, cb)
          if (elemTypeIsPrimitive) {
            cb.invokestatic(boxedElemDesc, "valueOf", MethodTypeDesc.of(boxedElemDesc, unboxDesc(boxedElemDesc)))
          }
          cb.aastore()
          arrayIdx += 1
        }
        genValueStore(assigned, currScope, cb)

      case IRcorne.NumNeg(assigned, operand) =>
        genValueLoad(operand, currScope, cb)
        if (typeKindOf(operand, currScope) == DOUBLE) {
          cb.dneg()
        } else {
          cb.ineg()
        }
        genValueStore(assigned, currScope, cb)

      case IRcorne.Add(assigned, lhs, rhs) if disableOverflowChecks => genArithKindBinop(assigned, lhs, rhs, currScope, cb, _.iadd(), _.dadd())
      case IRcorne.Sub(assigned, lhs, rhs) if disableOverflowChecks => genArithKindBinop(assigned, lhs, rhs, currScope, cb, _.isub(), _.dsub())
      case IRcorne.Mul(assigned, lhs, rhs) if disableOverflowChecks => genArithKindBinop(assigned, lhs, rhs, currScope, cb, _.imul(), _.dmul())
      case IRcorne.Div(assigned, lhs, rhs) if disableOverflowChecks => genArithKindBinop(assigned, lhs, rhs, currScope, cb, _.idiv(), _.ddiv())
      case IRcorne.Add(assigned, lhs, rhs) => genArithExactBinop(assigned, lhs, rhs, currScope, cb, "addExact", _.dadd())
      case IRcorne.Sub(assigned, lhs, rhs) => genArithExactBinop(assigned, lhs, rhs, currScope, cb, "subtractExact", _.dsub())
      case IRcorne.Mul(assigned, lhs, rhs) => genArithExactBinop(assigned, lhs, rhs, currScope, cb, "multiplyExact", _.dmul())
      case IRcorne.Div(assigned, lhs, rhs) => genArithExactBinop(assigned, lhs, rhs, currScope, cb, "divideExact", _.ddiv())
      case IRcorne.Rem(assigned, lhs, rhs) => genArithKindBinop(assigned, lhs, rhs, currScope, cb, _.irem(), _.drem())

      case IRcorne.LogicNeg(assigned, operand) =>
        genValueLoad(operand, currScope, cb)
        val pushTrueLabel = cb.newLabel()
        val endLabel = cb.newLabel()
        cb.ifeq(pushTrueLabel)
        cb.iconst_0()
        cb.goto_(endLabel)
        cb.labelBinding(pushTrueLabel)
        cb.iconst_1()
        cb.labelBinding(endLabel)
        genValueStore(assigned, currScope, cb)

      case And(assigned, lhs, rhs) => genArithKindBinop(assigned, lhs, rhs, currScope, cb, _.iand(), _ => assert(false))
      case Or(assigned, lhs, rhs) => genArithKindBinop(assigned, lhs, rhs, currScope, cb, _.ior(), _ => assert(false))

      case IRcorne.Equal(assigned, lhs, rhs) if typeKindIsOneOf(INT, BOOLEAN)(lhs, currScope) && typeKindIsOneOf(INT, BOOLEAN)(rhs, currScope) =>
        genIntCompBinop(assigned, lhs, rhs, currScope, cb, _.if_icmpeq(_))

      case IRcorne.Leq(assigned, lhs, rhs) if typeKindOf(lhs, currScope) == INT && typeKindOf(rhs, currScope) == INT =>
        genIntCompBinop(assigned, lhs, rhs, currScope, cb, _.if_icmple(_))
      case IRcorne.Lt(assigned, lhs, rhs) if typeKindOf(lhs, currScope) == INT && typeKindOf(rhs, currScope) == INT =>
        genIntCompBinop(assigned, lhs, rhs, currScope, cb, _.if_icmplt(_))

      case IRcorne.Equal(assigned, lhs, rhs) if typeKindIsOneOf(INT, DOUBLE, CHAR)(lhs, currScope) && typeKindIsOneOf(INT, DOUBLE, CHAR)(rhs, currScope) =>
        genDoubleCompBinop(assigned, lhs, rhs, currScope, cb, _.ifeq(_))
      case IRcorne.Leq(assigned, lhs, rhs) if typeKindIsOneOf(INT, DOUBLE, CHAR)(lhs, currScope) && typeKindIsOneOf(INT, DOUBLE, CHAR)(rhs, currScope) =>
        genDoubleCompBinop(assigned, lhs, rhs, currScope, cb, _.ifle(_))
      case IRcorne.Lt(assigned, lhs, rhs) if typeKindIsOneOf(INT, DOUBLE, CHAR)(lhs, currScope) && typeKindIsOneOf(INT, DOUBLE, CHAR)(rhs, currScope) =>
        genDoubleCompBinop(assigned, lhs, rhs, currScope, cb, _.iflt(_))

      case IRcorne.Equal(assigned, lhs, rhs) =>
        genValueLoad(lhs, currScope, cb)
        ensureAssignable(AnyType, dealiasedTypeOf(lhs, currScope), cb)
        genValueLoad(rhs, currScope, cb)
        ensureAssignable(AnyType, dealiasedTypeOf(rhs, currScope), cb)
        cb.invokestatic(ClassDesc.ofInternalName(objectsInternalName), "equals", MethodTypeDesc.of(CD_boolean, CD_Object, CD_Object))
        genValueStore(assigned, currScope, cb)

      case IRcorne.RefEqual(assigned, lhs, rhs) if typeKindOf(lhs, currScope) == TypeKind.REFERENCE && typeKindOf(rhs, currScope) == TypeKind.REFERENCE =>
        genValueLoad(lhs, currScope, cb)
        genValueLoad(rhs, currScope, cb)
        val trueLabel = cb.newLabel()
        val endLabel = cb.newLabel()
        cb.if_acmpeq(trueLabel)
        cb.iconst_0()
        cb.goto_(endLabel)
        cb.labelBinding(trueLabel)
        cb.iconst_1()
        cb.labelBinding(endLabel)
        genValueStore(assigned, currScope, cb)

      case refEq@IRcorne.RefEqual(assigned, lhs, rhs) =>
        throw AssertionError(s"unexpected reference equality comparison between ${dealiasedTypeOf(lhs, currScope)} and ${dealiasedTypeOf(rhs, currScope)}")

      case IRcorne.Leq(assigned, lhs, rhs) =>
        throw AssertionError(s"unexpected Leq between ${dealiasedTypeOf(lhs, currScope)} and ${dealiasedTypeOf(rhs, currScope)}")
      case IRcorne.Lt(assigned, lhs, rhs) =>
        throw AssertionError(s"unexpected Lt between ${dealiasedTypeOf(lhs, currScope)} and ${dealiasedTypeOf(rhs, currScope)}")

      case fr@IRcorne.FieldRead(assigned, owner, field) =>
        val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
        val ownerDesc = tConv.descriptorFor(field.getReceiverSigUnsafe.id)
        genValueLoad(owner, currScope, cb)
        cb.getfield(ownerDesc, field.fieldId.stringId, tConv.descriptorFor(field.getReceiverSigUnsafe.fields.apply(field.fieldId).tpe))
        if (!(funGenCtx.isSyntheticAccessor && fr.getIdxInScopeOpt.get == 0)) {
          ensureAssignable(dealiasedTypeOf(assigned, currScope), field.getFieldUnsafe.tpe, cb)
          genValueStore(assigned, currScope, cb)
        }

      case IRcorne.FieldWrite(owner, field, rhs) =>
        val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
        val ownerDesc = tConv.descriptorFor(field.getReceiverSigUnsafe.id)
        genValueLoad(owner, currScope, cb)
        genValueLoad(rhs, currScope, cb)
        ensureAssignable(field.getFieldUnsafe.tpe, dealiasedTypeOf(rhs, currScope), cb)
        cb.putfield(ownerDesc, field.fieldId.stringId, tConv.descriptorFor(field.getReceiverSigUnsafe.fields.apply(field.fieldId).tpe))

      case InvokeFunc(assigned, receiver, func, typeArgs, args, valuesSnapshot) if StdLibFunctions.staticRedirectFor(func.getFunSigUnsafe).isDefined =>
        val funSig = func.getFunSigUnsafe
        val (definingClassDesc, funName, funDesc) = StdLibFunctions.staticRedirectFor(funSig).get
        generateArgsList(args, funSig, Map.empty, cb, currScope)
        cb.invokestatic(definingClassDesc, funName, funDesc)
        ensureAssignable(dealiasedTypeOf(assigned, currScope), funSig.retType, cb)
        genValueStore(assigned, currScope, cb)

      // array instantiation
      case instantiate@IRcorne.InvokeFunc(assigned, receiver, func, typeArgs, List(sizeVal, initClosureVal), valuesSnapshot) if isFunc(arrayTypeId.asCompanionId, FunctionDescriptor(ConstructorFunId, 2))(func.getFunSigUnsafe) =>
        val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
        val NamedType(StdLib.arrayTypeId, List(elemType), Nil) = getRuntimeType(func.getInstantiatedReturnTypeUnsafe): @unchecked
        val elemDesc = tConv.descriptorFor(elemType)
        genValueLoad(sizeVal, currScope, cb)
        cb.anewarray(if elemDesc.isPrimitive then boxDesc(elemDesc) else elemDesc)
        genValueStore(assigned, currScope, cb)
        val counterSlot = funGenCtx.allocateSlotOfSize(TypeKind.INT.slotSize())
        cb.iconst_0()
        cb.istore(counterSlot)
        // LOOP CONDITION START
        val initLoopStartLabel = cb.newBoundLabel()
        val loopExitLabel = cb.newLabel()
        cb.iload(counterSlot)
        genValueLoad(sizeVal, currScope, cb)
        cb.isub()
        cb.ifge(loopExitLabel)
        // LOOP BODY START
        genValueLoad(assigned, currScope, cb)
        cb.iload(counterSlot)
        // invoke the initialization closure, it takes a single argument, wrapped in an array
        genValueLoad(initClosureVal, currScope, cb)
        cb.iconst_1()
        cb.anewarray(CD_Integer)
        cb.dup()
        cb.iconst_0()
        cb.iload(counterSlot)
        cb.invokestatic(CD_Integer, "valueOf", MethodTypeDesc.of(CD_Integer, CD_int))
        cb.aastore()
        generateClosureCallWithOutUnboxIfNeeded(TypeKind.REFERENCE, boxDesc(tConv.descriptorFor(elemType)), cb)
        cb.aastore()
        cb.iinc(counterSlot, 1)
        cb.goto_(initLoopStartLabel)
        // LOOP END
        cb.labelBinding(loopExitLabel)
        cb.nop()

      case IRcorne.InvokeFunc(assigned, receiver, func, typeArgs, args, valuesSnapshot) if isFunc(arrayTypeId, getFunId, 1)(func.getFunSigUnsafe) =>
        genValueLoad(receiver, currScope, cb)
        genValueLoad(args.head, currScope, cb)
        cb.aaload()
        if (typeKindOf(assigned, currScope) != TypeKind.REFERENCE) {
          val elemTypeDescUnboxed = typeDescOf(assigned, currScope)
          val elemTypeDescBoxed = boxDesc(elemTypeDescUnboxed)
          if (typeDescOf(receiver, currScope).componentType() == CD_Object) {
            cb.checkcast(elemTypeDescBoxed)
          }
          cb.invokevirtual(elemTypeDescBoxed, unboxingFunc(elemTypeDescBoxed), MethodTypeDesc.of(unboxDesc(elemTypeDescBoxed)))
        }
        genValueStore(assigned, currScope, cb)

      case IRcorne.InvokeFunc(assigned, receiver, func, typeArgs, args, valuesSnapshot) if isFunc(arrayTypeId, arraySetFunId, 2)(func.getFunSigUnsafe) =>
        genValueLoad(receiver, currScope, cb)
        genValueLoad(args.head, currScope, cb)
        genValueLoad(args(1), currScope, cb)
        if (typeKindOf(args(1), currScope) != TypeKind.REFERENCE) {
          val elemTypeDescUnboxed = typeDescOf(args(1), currScope)
          val elemTypeDescBoxed = boxDesc(elemTypeDescUnboxed)
          cb.invokestatic(elemTypeDescBoxed, "valueOf", MethodTypeDesc.of(elemTypeDescBoxed, elemTypeDescUnboxed))
        }
        cb.aastore()

      case IRcorne.InvokeFunc(assigned, receiver, func, typeArgs, args, valuesSnapshot) if isFunc(arrayTypeId, arraySizeFunId, 0)(func.getFunSigUnsafe) =>
        genValueLoad(receiver, currScope, cb)
        cb.arraylength()
        genValueStore(assigned, currScope, cb)

      case IRcorne.InvokeFunc(assigned, receiver, func, typeArgs, args, valuesSnapshot) =>
        val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
        val funSig = func.getFunSigUnsafe
        val isStaticStringFunc = StdLib.hasReceiver(stringTypeId)(funSig) && StdLibFunctions.stringFuncRedirectFor(funSig).isEmpty
        val isStaticArrayFunc = StdLib.hasReceiver(arrayTypeId)(funSig)
        val isStaticFunc = isStaticStringFunc || isStaticArrayFunc
        genValueLoad(receiver, currScope, cb)
        val NamedType(receiverTypeId, receiverTypeArgs, _) = funSig.receiverType: @unchecked
        val recTypeSig = resolCtx.resolveTypeSigAs[RuntimeTypeSignature](receiverTypeId).get
        val typeArgsSubst = Map.from(recTypeSig.typeParams.map(tp => tp.tid -> tp.upperBoundOpt.getOrElse(NullableType(AnyType))) ++ funSig.typeParams.map(tp => tp.tid -> tp.upperBoundOpt.getOrElse(NullableType(AnyType))))
        generateArgsList(args, funSig, typeArgsSubst, cb, currScope)
        val (targetReceiverDesc, targetFunName, targetFunDesc) = StdLibFunctions.stringFuncRedirectFor(funSig) match {
          case Some(targetFunId, targetFunDesc) => (CD_String, targetFunId, targetFunDesc)
          case None => (tConv.descriptorFor(receiverTypeId), funSig.functionName.stringId, mkFunDesc(funSig, extractParams = if isStaticFunc then _.paramsInclThis else _.paramsWithoutThis))
        }
        if (isStaticFunc) {
          val ownerTypeDesc = {
            if isStaticStringFunc then ClassDesc.ofInternalName(licorneCoreStringInternalName)
            else if isStaticArrayFunc then ClassDesc.of(arrayTypeId.stringId)
            else throw AssertionError("unknown owner for static method")
          }
          cb.invokestatic(ownerTypeDesc, targetFunName, targetFunDesc)
        } else if (recTypeSig.isInstanceOf[ConcreteTypeSig]) {
          cb.invokevirtual(targetReceiverDesc, targetFunName, targetFunDesc)
        } else {
          cb.invokeinterface(targetReceiverDesc, targetFunName, targetFunDesc)
        }
        ensureAssignable(dealiasedTypeOf(assigned, currScope), funSig.retType, cb)
        genValueStore(assigned, currScope, cb)

      case IRcorne.InvokeClosure(assigned, callee, closureTypingTarget, args) =>
        generateClosureCall(assigned, callee, args, currScope, cb)

      case IRcorne.InvokeEffect(assigned, capability, args, varsnap) =>
        generateClosureCall(assigned, capability, args, currScope, cb)

      case IRcorne.MkClosure(assigned, params, body, uniqueRetOpt, isPure, closureTypeName) =>
        val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
        val freeVals = computeFreeVals(body, params, currScope)
        val closureClassDesc = generateClosureClass(closureTypeName, params, body, freeVals, funGenCtx.rootEnclosingTypeName, closureIsHandler = false)
        instantiateAndInitializeClosure(closureClassDesc, freeVals, currScope, cb)
        genValueStore(assigned, currScope, cb)

      case IRcorne.MkHeapVar(assigned) =>
        val slot = allocateAndDeclare(assigned, cb, currScope)
        cb.new_(heapVarDesc)
        cb.dup()
        cb.aconst_null()
        cb.invokespecial(heapVarDesc, INIT_NAME, MethodTypeDesc.of(CD_void, CD_Object))
        cb.astore(slot)

      case IRcorne.HeapVarRead(assigned, heapVar) =>
        genValueLoad(heapVar, currScope, cb)
        cb.invokevirtual(heapVarDesc, heapVarGetFunId.stringId, MethodTypeDesc.of(CD_Object))
        val kindOfAssigned = typeKindOf(assigned, currScope)
        if (kindOfAssigned == TypeKind.VOID) {
          cb.pop()
        } else if (kindOfAssigned != TypeKind.REFERENCE) {
          val assignedTypeDescUnboxed = typeDescOf(assigned, currScope)
          val assignedTypeDescBoxed = boxDesc(assignedTypeDescUnboxed)
          cb.checkcast(assignedTypeDescBoxed)
          cb.invokevirtual(assignedTypeDescBoxed, unboxingFunc(assignedTypeDescBoxed), MethodTypeDesc.of(assignedTypeDescUnboxed))
        } else {
          cb.checkcast(typeDescOf(assigned, currScope))
        }
        genValueStore(assigned, currScope, cb)

      case IRcorne.HeapVarWrite(heapVar, newValue) =>
        genValueLoad(heapVar, currScope, cb)
        genValueLoad(newValue, currScope, cb)
        if (typeKindOf(newValue, currScope) != TypeKind.REFERENCE) {
          val assignedTypeDescUnboxed = typeDescOf(newValue, currScope)
          val assignedTypeDescBoxed = boxDesc(assignedTypeDescUnboxed)
          cb.invokestatic(assignedTypeDescBoxed, "valueOf", MethodTypeDesc.of(assignedTypeDescBoxed, assignedTypeDescUnboxed))
        }
        cb.invokevirtual(heapVarDesc, heapVarSetFunId.stringId, MethodTypeDesc.of(CD_void, CD_Object))

      case IRcorne.TypeTest(assigned, testedValue, testedTypeId) =>
        val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
        genValueLoad(testedValue, currScope, cb)
        cb.instanceOf(tConv.descriptorFor(testedTypeId))
        genValueStore(assigned, currScope, cb)

      case IRcorne.Cast(inValue, target) =>
        val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
        genValueLoad(inValue, currScope, cb)
        cb.checkcast(tConv.descriptorFor(target))
        genValueStore(inValue, currScope, cb)

      case conv@IRcorne.Conversion(assigned, inValue, targetType) =>
        import compiler.lang.TypeConversion.*
        val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
        conv.forceGetTypeConversion match {
          case None => generateInstr(AssignVal(assigned, inValue), cb, currScope)
          case Some(conversion) =>
            genValueLoad(inValue, currScope, cb)
            conversion match {
              case Int2Double => cb.i2d()
              case Double2Int => cb.d2i()
              case IntToChar => cb.i2c()
              case CharToInt => ()
            }
            genValueStore(assigned, currScope, cb)
        }

      case hCast@IRcorne.HybridCast(inValue) =>
        hCast.getModeUnsafe match {
          case HybridCastMode.AssertPredicate(predicate, compiledPredicate, resultValue) =>
            val skipThrowLabel = cb.newLabel()
            for (instr <- compiledPredicate) {
              generateInstr(instr, cb, currScope)
            }
            genValueLoad(resultValue, currScope, cb)
            cb.ifne(skipThrowLabel)
            cb.new_(assertionErrorDesc)
            cb.dup()
            cb.ldc(s"assertion ${SourceLevelFormulaPrinter.prettyprint(predicate)} failed")
            cb.invokespecial(assertionErrorDesc, INIT_NAME, assertionErrorConstrDesc)
            cb.athrow()
            cb.labelBinding(skipThrowLabel)
            cb.nop()
          case HybridCastMode.AssertNonNull(nonNullType) =>
            val skipThrowLabel = cb.newLabel()
            genValueLoad(inValue, currScope, cb)
            cb.ifnonnull(skipThrowLabel)
            cb.new_(assertionErrorDesc)
            cb.dup()
            cb.ldc(s"non nullity assertion failed")
            cb.invokespecial(assertionErrorDesc, INIT_NAME, assertionErrorConstrDesc)
            cb.athrow()
            cb.labelBinding(skipThrowLabel)
            val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
            val nonNullTypeDesc = tConv.descriptorFor(nonNullType)
            if (nonNullTypeDesc.isPrimitive) {
              val boxedDesc = boxDesc(nonNullTypeDesc)
              genValueLoad(inValue, currScope, cb)
              cb.invokevirtual(boxedDesc, unboxingFunc(boxedDesc), MethodTypeDesc.of(nonNullTypeDesc))
              if (descToKind(nonNullTypeDesc).slotSize() == 2) {
                funGenCtx.allocateSlot(2, inValue, isOverwrite = true)
              }
              inValue.definingScope.unsafeDirectSaveType(inValue, nonNullType)
              genValueStore(inValue, currScope, cb)
            } else {
              cb.nop()
            }
        }

      case IRcorne.Return(retVal) if funGenCtx.closureInfoOpt.exists(_.disambiguationCodeIfHandler.isDefined) =>
        val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
        val handlerEndSignalDesc = tConv.descriptorFor(StdLib.handlerEndSignalTypeId)
        val disambiguationCode = funGenCtx.closureInfoOpt.get.disambiguationCodeIfHandler.get
        cb.new_(handlerEndSignalDesc)
        cb.dup()
        genValueLoad(retVal, currScope, cb)
        ensureAssignable(NullableType(AnyType), dealiasedTypeOf(retVal, currScope), cb)
        cb.ldc(cb.constantPool().stringEntry(disambiguationCode))
        cb.invokespecial(handlerEndSignalDesc, INIT_NAME, MethodTypeDesc.of(CD_void, CD_Object, CD_String))
        cb.athrow()
        throw TerminateScopeSignal

      case ret@IRcorne.Return(retVal) =>
        val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
        val retType = funGenCtx.expRetType
        if (!(funGenCtx.isSyntheticAccessor && ret.getIdxInScopeOpt.get == 1)) {
          genValueLoad(retVal, currScope, cb)
          ensureAssignable(retType, dealiasedTypeOf(retVal, currScope), cb)
        }
        cb.return_(tConv.kindFor(retType))
        throw TerminateScopeSignal

      case IRcorne.Resume(resumeVal) =>
        assert(funGenCtx.closureInfoOpt.get.disambiguationCodeIfHandler.isDefined)
        genValueLoad(resumeVal, currScope, cb)
        ensureAssignable(NullableType(AnyType), dealiasedTypeOf(resumeVal, currScope), cb)
        cb.areturn()
        throw TerminateScopeSignal

      case IRcorne.Panic(msg) =>
        cb.new_(assertionErrorDesc)
        cb.dup()
        genValueLoad(msg, currScope, cb)
        cb.invokespecial(assertionErrorDesc, INIT_NAME, assertionErrorConstrDesc)
        cb.athrow()
        throw TerminateScopeSignal

      case IRcorne.LocalDecl(localId, tpe) => ()

      case IRcorne.Unreachable() =>
        cb.new_(assertionErrorDesc)
        cb.dup()
        cb.ldc(unreachablePathMessage)
        cb.invokespecial(assertionErrorDesc, INIT_NAME, assertionErrorConstrDesc)
        cb.athrow()
        throw TerminateScopeSignal
    }
  }

  private def generateClosureCall(assigned: IdValue, callee: IdValue, args: List[IdValue], currScope: Scope, cb: CodeBuilder)
                                 (using funGenCtx: FunctionGenerationContext)
                                 (using TypeParamsContext, DealiasingContext, GlobalValuesContext): Unit = {
    genValueLoad(callee, currScope, cb)
    cb.loadConstant(args.size)
    val argsArraySlot = funGenCtx.allocateSlotOfSize(1)
    cb.anewarray(CD_Object)
    cb.dup()
    cb.astore(argsArraySlot)
    for ((arg, idx) <- args.zipWithIndex) {
      cb.aload(argsArraySlot)
      cb.loadConstant(idx)
      genValueLoad(arg, currScope, cb)
      if (typeKindOf(arg, currScope) != TypeKind.REFERENCE) {
        val unboxedDesc = typeDescOf(arg, currScope)
        val boxedDesc = boxDesc(unboxedDesc)
        cb.invokestatic(boxedDesc, "valueOf", MethodTypeDesc.of(boxedDesc, unboxedDesc))
      }
      cb.aastore()
    }
    val assignedKind = typeKindOf(assigned, currScope)
    val assignedUnboxedDesc = typeDescOf(assigned, currScope)
    generateClosureCallWithOutUnboxIfNeeded(assignedKind, assignedUnboxedDesc, cb)
    genValueStore(assigned, currScope, cb)
  }

  /**
   * Leaves the produced closure on the stack
   */
  private def instantiateAndInitializeClosure(closureClassDesc: ClassDesc, freeVals: SeqMap[IdValue, Type], currScope: Scope, cb: CodeBuilder)
                                             (using TypeParamsContext, FunctionGenerationContext, DealiasingContext, GlobalValuesContext): Unit = {
    val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
    cb.new_(closureClassDesc)
    cb.dup()
    for ((fv, tpe) <- freeVals) {
      genValueLoad(fv, currScope, cb)
    }
    cb.invokespecial(closureClassDesc, INIT_NAME, MethodTypeDesc.of(CD_void, freeVals.map((_, tpe) => tConv.descriptorFor(tpe)).toSeq *))
  }

  private def generateClosureCallWithOutUnboxIfNeeded(assignedKind: TypeKind, assignedUnboxedDesc: ClassDesc, cb: CodeBuilder) = {
    cb.invokeinterface(ClassDesc.of(StdLib.closureTypeId.stringId), closureFunName, MethodTypeDesc.of(CD_Object, CD_Object.arrayType()))
    if (assignedKind == TypeKind.VOID) {
      cb.pop()
    } else if (assignedKind != TypeKind.REFERENCE) {
      val boxedDesc = boxDesc(assignedUnboxedDesc)
      cb.checkcast(boxedDesc)
      cb.invokevirtual(boxedDesc, unboxingFunc(boxedDesc), MethodTypeDesc.of(assignedUnboxedDesc))
    } else {
      cb.checkcast(assignedUnboxedDesc)
    }
  }

  private def generateArgsList(args: List[IdValue], funSig: FunctionSignature, typeArgsSubst: Map[TypeIdentifier, Type], cb: CodeBuilder, currScope: Scope)
                              (using TypeParamsContext, FunctionGenerationContext, DealiasingContext, SimplifiedSubtypingContext, GlobalValuesContext): Unit = {
    for ((arg, paramType) <- args.zip(funSig.paramsWithoutThis.map(_._2.substitute(typeArgsSubst, Map.empty)))) {
      genValueLoad(arg, currScope, cb)
      ensureAssignable(paramType, dealiasedTypeOf(arg, currScope), cb)
    }
  }

  private def generateClosureClass(closureTypeName: TypeIdentifier, params: List[(Formulas.NamedIdValue, Type)], body: Scope,
                                   freeVals: SeqMap[IdValue, Type], enclosingClassId: TypeIdentifier, closureIsHandler: Boolean)
                                  (using tpCtx: TypeParamsContext, dealiasingCtx: DealiasingContext, classHierarchyResolver: ClassHierarchyResolver,
                                   globalValsCtx: GlobalValuesContext, subtypingCtx: SimplifiedSubtypingContext, resolCtx: ResolutionContext): ClassDesc = {
    val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
    val freeValFields = freeVals.map((fv, tpe) => mkFieldNameForFreeVal(fv) -> (fv, tpe))
    val closureClassDesc = ClassDesc.of(closureTypeName.stringId)
    ClassFile.of(ClassHierarchyResolverOption.of(classHierarchyResolver)).buildTo(
      mkPathToClass(closureTypeName),
      closureClassDesc,
      clb => {

        body.getPosition.foreach { pos =>
          clb.`with`(SourceFileAttribute.of(pos.srcCodeProviderName))
        }

        clb.withInterfaceSymbols(ClassDesc.of(StdLib.closureTypeId.stringId))

        for ((fldId, (fv, tpe)) <- freeValFields) {
          clb.withField(fldId, tConv.descriptorFor(tpe), ClassFile.ACC_PRIVATE | ClassFile.ACC_FINAL)
        }

        clb.withMethod(INIT_NAME, MethodTypeDesc.of(CD_void, freeVals.map((_, tpe) => tConv.descriptorFor(tpe)).toSeq *), ClassFile.ACC_PUBLIC, mb => {
          mb.withCode(cb => {
            cb.aload(0)
            cb.invokespecial(CD_Object, INIT_NAME, MethodTypeDesc.of(CD_void))
            var slotIdx = 1
            for ((fldName, (fldFv, fldType)) <- freeValFields) {
              val k = tConv.kindFor(fldType)
              cb.aload(0)
              cb.loadLocal(k, slotIdx)
              cb.putfield(closureClassDesc, fldName, tConv.descriptorFor(fldType))
              slotIdx += k.slotSize()
            }
            cb.return_()
          })
        })

        val runFunGenCtx = FunctionGenerationContext(globalValsCtx, tpCtx, isSyntheticAccessor = false, enclosingClassId, NullableType(AnyType), Some(
          freeValFields.map { case (fldName, (fv, tpe)) => (fv, (fldName, tpe)) }, closureClassDesc, Option.when(closureIsHandler)(closureTypeName.stringId)
        ))
        clb.withMethod(closureFunName, MethodTypeDesc.of(CD_Object, CD_Object.arrayType()), ClassFile.ACC_PUBLIC, mb => {
          mb.withCode(cb => {
            runFunGenCtx.allocateSlotOfSize(1) // slot for this
            val argsArraySlot = runFunGenCtx.allocateSlotOfSize(1)
            for (((paramVal, paramType), paramIdx) <- params.zipWithIndex) {
              val paramSlot = allocateAndDeclare(paramVal, cb, body)(using runFunGenCtx)
              cb.aload(argsArraySlot)
              cb.loadConstant(paramIdx)
              cb.aaload()
              val paramKind = tConv.kindFor(paramType)
              val paramDesc = tConv.descriptorFor(paramType)
              if (paramKind == TypeKind.REFERENCE) {
                cb.checkcast(paramDesc)
              } else {
                val boxedTypeDesc = boxDesc(paramDesc)
                cb.checkcast(boxedTypeDesc)
                cb.invokevirtual(boxedTypeDesc, unboxingFunc(boxedTypeDesc), MethodTypeDesc.of(paramDesc))
              }
              cb.storeLocal(paramKind, paramSlot)
            }
            generateScope(body, cb)(using runFunGenCtx)
            if (!body.hasExited) {
              cb.aconst_null()
              cb.areturn()
            }
          })
        })

      }
    )
    closureClassDesc
  }

  private def computeFreeVals(targetScope: Scope, params: List[(NamedIdValue, Type)], currScope: Scope)
                             (using TypeParamsContext, DealiasingContext): SeqMap[IdValue, Type] = {
    val paramsSet = params.map(_._1).toSet[IdValue]
    SeqMap.from(
      targetScope.freeVals.toList.filterNot(paramsSet.contains)
        .filterNot(_.isInstanceOf[UninterpretedConstIdValue])
        .map(fv => fv -> getRuntimeType(dealiasedTypeOf(fv, currScope)))
        .filter((idVal, tpe) => tpe != NothingType)
    )
  }

  private def mkFieldNameForFreeVal(fv: IdValue): String =
    s"fv${fv.uid}" ++ (fv match {
      case fv: NamedIdValue => fv.name
      case IntermediateIdValue(definingScope, uid, nameHint) => nameHint
    })

  private def genValueMove(to: IdValue, from: IdValue, currScope: Scope, cb: CodeBuilder)
                          (using funcGenCtx: FunctionGenerationContext, dealiasingCtx: DealiasingContext, simplifiedSubtypingCtx: SimplifiedSubtypingContext, globalValsCtx: GlobalValuesContext): Unit = {
    given TypeParamsContext = funcGenCtx.typeParamsCtx

    val typeDescOfTo = typeDescOf(to, currScope)
    val typeDescOfFrom = typeDescOf(from, currScope)
    if (!funcGenCtx.hasSlotFor(from) || funcGenCtx.hasSlotFor(to) || funcGenCtx.getSlot(from) != allocateAndDeclareIfNew(to, currScope, cb) || typeDescOfFrom != typeDescOfTo) {
      genValueLoad(from, currScope, cb)
      ensureAssignable(dealiasedTypeOf(to, currScope), dealiasedTypeOf(from, currScope), cb)
      genValueStore(to, currScope, cb)
    }
  }

  private def genValueLoad(idVal: IdValue, currScope: Scope, cb: CodeBuilder, isHeapVarRefLoad: Boolean = false)
                          (using funcGenCtx: FunctionGenerationContext, dealiasingCtx: DealiasingContext, globalValsCtx: GlobalValuesContext): Unit = {
    given TypeParamsContext = funcGenCtx.typeParamsCtx

    idVal match {
      case _ if funcGenCtx.isNullVal(idVal) =>
        cb.aconst_null()
      case _ if funcGenCtx.isFieldLoad(idVal) =>
        val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
        val closureInfo = funcGenCtx.closureInfoOpt.get
        val (fldName, fldType) = closureInfo.freeValFields.apply(idVal)
        cb.aload(0)
        cb.getfield(closureInfo.closureClassDesc, fldName, tConv.descriptorFor(fldType))
      case _ =>
        val kind = if idVal.isInstanceOf[HeapVarIdValue] then TypeKind.REFERENCE else typeKindOf(idVal, currScope)
        if (kind != VOID) {
          if (funcGenCtx.hasSlotFor(idVal)) {
            val slot = funcGenCtx.getSlot(idVal)
            cb.loadLocal(kind, slot)
          } else {
            val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
            val objId = globalValsCtx.getNameOfObject(idVal).getOrElse(throw AssertionError(s"$idVal is unknown"))
            val objDesc = tConv.descriptorFor(objId)
            cb.getstatic(objDesc, objectInstanceFieldName, objDesc)
          }
        }
    }
  }

  private def genValueStore(idVal: IdValue, currScope: Scope, cb: CodeBuilder)
                           (using funcGenCtx: FunctionGenerationContext, dealiasingCtx: DealiasingContext): Unit = {
    given TypeParamsContext = funcGenCtx.typeParamsCtx

    val kind = typeKindOf(idVal, currScope)
    if (kind != VOID) {
      val slot = allocateAndDeclareIfNew(idVal, currScope, cb)
      cb.storeLocal(kind, slot)
    }
  }

  /**
   * Adds instructions for boxing, unboxing, or cast, if needed
   */
  private def ensureAssignable(dstType: Type, srcType: Type, cb: CodeBuilder)
                              (using tpCtx: TypeParamsContext, dealiasingCtx: DealiasingContext, simplifiedSubtypingCtx: SimplifiedSubtypingContext): Unit = {
    val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
    val dstDesc = tConv.descriptorFor(dstType)
    val dstKind = tConv.kindFor(dstType)
    val srcDesc = tConv.descriptorFor(srcType)
    val srcKind = tConv.kindFor(srcType)
    if (srcType == NullType && dstDesc.isPrimitive) {
      cb.new_(assertionErrorDesc)
      cb.dup()
      cb.ldc(nullUnboxingMessage)
      cb.invokespecial(assertionErrorDesc, INIT_NAME, assertionErrorConstrDesc)
      cb.athrow()
    } else if (srcType == NullType || srcKind == TypeKind.VOID && dstKind == TypeKind.VOID) {
      // nothing to do
    } else if (srcKind == TypeKind.VOID && dstKind != TypeKind.VOID) {
      cb.aconst_null()
    } else if (dstKind == TypeKind.VOID && srcKind != TypeKind.VOID) {
      cb.pop()
    } else if (dstKind == TypeKind.DOUBLE && srcKind == TypeKind.INT) {
      cb.i2d()
    } else if (dstKind == TypeKind.INT && srcKind == TypeKind.DOUBLE) {
      cb.d2i()
    } else if (srcKind == TypeKind.INT && dstKind == TypeKind.CHAR) {
      cb.i2c()
    } else if (srcDesc.isPrimitive && !dstDesc.isPrimitive) {
      val srcBoxedDesc = boxDesc(srcDesc)
      cb.invokestatic(srcBoxedDesc, "valueOf", MethodTypeDesc.of(srcBoxedDesc, srcDesc))
    } else if (!srcDesc.isPrimitive && dstDesc.isPrimitive) {
      val dstBoxedDesc = boxDesc(dstDesc)
      if (srcDesc != dstBoxedDesc) {
        cb.checkcast(dstBoxedDesc)
      }
      cb.invokevirtual(dstBoxedDesc, unboxingFunc(dstBoxedDesc), MethodTypeDesc.of(dstDesc))
    } else (getRuntimeType(dstType), getRuntimeType(srcType)) match {
      case (drt, srt) if drt == srt => ()
      case (NamedType(dstTypeId, _, _), NamedType(srcTypeId, _, _)) if !simplifiedSubtypingCtx.isSubtype(srcTypeId, dstTypeId) =>
        cb.checkcast(dstDesc)
      case (NamedType(dstTypeId, _, _), _) =>
        cb.checkcast(dstDesc)
      case _ => ()
    }
  }

  private def handleBoxing(dstDesc: ClassDesc, srcDesc: ClassDesc, cb: CodeBuilder): Unit = if (srcDesc != dstDesc) {
    if (srcDesc == CD_void) {
      cb.aconst_null()
    } else if (dstDesc == CD_void && descToKind(srcDesc).slotSize() == 2) {
      cb.pop2()
    } else if (dstDesc == CD_void) {
      cb.pop()
    } else if (srcDesc.isPrimitive) {
      val srcDescBoxed = boxDesc(srcDesc)
      cb.invokestatic(srcDescBoxed, "valueOf", MethodTypeDesc.of(srcDescBoxed, srcDesc))
    } else if (dstDesc.isPrimitive) {
      val dstDescBoxed = boxDesc(dstDesc)
      cb.checkcast(dstDescBoxed)
      cb.invokevirtual(dstDescBoxed, unboxingFunc(dstDescBoxed), MethodTypeDesc.of(dstDesc))
    }
  }

  private def descToKind(desc: ClassDesc): TypeKind = TypeKind.fromDescriptor(desc.descriptorString())

  private def unboxingFunc(boxedDesc: ClassDesc): String = boxedDesc match {
    case CD_Integer => "intValue"
    case CD_Boolean => "booleanValue"
    case CD_Double => "doubleValue"
    case CD_Character => "charValue"
    case boxedDesc => throw AssertionError(s"unexpected boxed type descriptor: $boxedDesc")
  }

  private def allocateAndDeclare(idVal: NamedIdValue, cb: CodeBuilder, currScope: Scope)
                                (using funGenCtx: FunctionGenerationContext, dealiasingCtx: DealiasingContext): Int = {
    given TypeParamsContext = funGenCtx.typeParamsCtx

    val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
    val tpe = rawTypeOf(idVal, currScope).getOrElse {
      throw AssertionError(s"type not found for value $idVal")
    }
    val kind = tConv.kindFor(tpe)
    val descr = tConv.descriptorFor(tpe)
    val slot = funGenCtx.allocateSlot(kind, idVal)
    idVal.name.split('.').lastOption.foreach { simplifiedName =>
      cb.localVariable(slot, simplifiedName, descr, cb.startLabel(), cb.endLabel())
    }
    slot
  }

  private def allocateAndDeclareIfNew(idVal: IdValue, currScope: Scope, cb: CodeBuilder)
                                     (using funcGenCtx: FunctionGenerationContext, dealiasingCtx: DealiasingContext): Int = {
    given TypeParamsContext = funcGenCtx.typeParamsCtx

    idVal match {
      case idVal: NamedIdValue if !funcGenCtx.hasSlotFor(idVal) =>
        allocateAndDeclare(idVal, cb, currScope)
      case _ =>
        funcGenCtx.getOrAllocSlot(typeKindOf(idVal, currScope), idVal)
    }
  }

  private def typeDescOf(idVal: IdValue, currScope: Scope)(using TypeParamsContext, DealiasingContext): ClassDesc = {
    val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
    val tpe = rawTypeOf(idVal, currScope).get
    tConv.descriptorFor(tpe)
  }

  private def typeKindOf(idVal: IdValue, currScope: Scope)(using TypeParamsContext, DealiasingContext): TypeKind = {
    val tConv = NonBoxingTypesConverter.fromAmbientDealiasingCtx
    rawTypeOf(idVal, currScope) match {
      case Some(tpe) => tConv.kindFor(tpe)
      case None => VOID
    }
  }

  private def typeKindIsOneOf(kinds: TypeKind*)(idVal: IdValue, currScope: Scope)(using TypeParamsContext, DealiasingContext): Boolean =
    kinds.contains(typeKindOf(idVal, currScope))

  private def genArithExactBinop(assigned: IdValue, lhs: IdValue, rhs: IdValue, currScope: Scope, cb: CodeBuilder, jvmMethodName: String, mkDoubleInstr: CodeBuilder => Unit)
                                (using FunctionGenerationContext, DealiasingContext, GlobalValuesContext): Unit = {
    genArithKindBinop(assigned, lhs, rhs, currScope, cb,
      _.invokestatic(javaLangMathDesc, jvmMethodName, MethodTypeDesc.of(CD_int, CD_int, CD_int)),
      mkDoubleInstr
    )
  }

  private def genArithKindBinop(assigned: IdValue, lhs: IdValue, rhs: IdValue, currScope: Scope, cb: CodeBuilder,
                                intOp: CodeBuilder => Unit, doubleOp: CodeBuilder => Unit)
                               (using FunctionGenerationContext, DealiasingContext, GlobalValuesContext): Unit = {
    given TypeParamsContext = summon[FunctionGenerationContext].typeParamsCtx

    val lhsKind = typeKindOf(lhs, currScope)
    val rhsKind = typeKindOf(rhs, currScope)
    genValueLoad(lhs, currScope, cb)
    if (lhsKind != DOUBLE && rhsKind == DOUBLE) {
      cb.i2d()
    }
    genValueLoad(rhs, currScope, cb)
    if (lhsKind == DOUBLE && rhsKind != DOUBLE) {
      cb.i2d()
    }
    if (lhsKind == DOUBLE || rhsKind == DOUBLE) {
      doubleOp(cb)
    } else {
      intOp(cb)
    }
    genValueStore(assigned, currScope, cb)
  }

  private def genIntCompBinop(assigned: IdValue, lhs: IdValue, rhs: IdValue, currScope: Scope, cb: CodeBuilder, mkCmpInstr: (ccb: CodeBuilder, trueLabel: Label) => Unit)
                             (using FunctionGenerationContext, DealiasingContext, GlobalValuesContext): Unit = {
    genValueLoad(lhs, currScope, cb)
    genValueLoad(rhs, currScope, cb)
    val trueLabel = cb.newLabel()
    val endLabel = cb.newLabel()
    mkCmpInstr(cb, trueLabel)
    cb.iconst_0()
    cb.goto_(endLabel)
    cb.labelBinding(trueLabel)
    cb.iconst_1()
    cb.labelBinding(endLabel)
    genValueStore(assigned, currScope, cb)
  }

  private def genDoubleCompBinop(assigned: IdValue, lhs: IdValue, rhs: IdValue, currScope: Scope, cb: CodeBuilder,
                                 mkBranchInstr: (ccb: CodeBuilder, trueLabel: Label) => Unit)
                                (using FunctionGenerationContext, DealiasingContext, GlobalValuesContext): Unit = {
    given TypeParamsContext = summon[FunctionGenerationContext].typeParamsCtx

    genValueLoad(lhs, currScope, cb)
    if (typeKindOf(lhs, currScope) != DOUBLE) {
      cb.i2d()
    }
    genValueLoad(rhs, currScope, cb)
    if (typeKindOf(rhs, currScope) != DOUBLE) {
      cb.i2d()
    }
    cb.dcmpg()
    val trueLabel = cb.newLabel()
    val endLabel = cb.newLabel()
    mkBranchInstr(cb, trueLabel)
    cb.iconst_0()
    cb.goto_(endLabel)
    cb.labelBinding(trueLabel)
    cb.iconst_1()
    cb.labelBinding(endLabel)
    genValueStore(assigned, currScope, cb)
  }

}
