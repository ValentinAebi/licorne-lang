package compiler.ircornegen

import compiler.identifiers.*
import compiler.ircornegen.FormulasCompilation.ResolTargetsHandlingMode
import compiler.ircornegen.ImportsScanner.PackagesInfo
import compiler.irs.asts.Asts
import compiler.irs.asts.Asts.{Expr, UnitLit}
import compiler.irs.ircorne.*
import compiler.irs.ircorne.Formulas.*
import compiler.irs.ircorne.IRcorne.*
import compiler.lang
import compiler.lang.*
import compiler.lang.Field.{ReassignableField, StableField}
import compiler.lang.Types.*
import compiler.lang.Types.PrimitiveType.{BooleanType, NothingType, UnitType}
import compiler.pipeline.CompilationStep.IRcorneGeneration
import compiler.pipeline.{CompilationStep, CompilerStep}
import compiler.program.Program
import compiler.reasoning.FormulasSimplification.simplifyFormula
import compiler.reasoning.VariableEvolution
import compiler.reporting.Errors.{Err, ErrorReporter, Warning}
import compiler.reporting.Position
import compiler.runners.StatsCollector
import compiler.stdlib.StdLib
import compiler.stdlib.StdLib.anyObjType
import compiler.typing.TypeCandidatesStore
import compiler.typing.contexts.TypeParamsContext.processTypeParamsAccumulating
import compiler.typing.contexts.{TypeParamsContext, TypeVariablesContext}
import compiler.util.{SeqSet, asIterableOfType, filterIsInstance, flattenIfAllDefined, mapVals}
import compiler.valproxies.ProxyStore
import compiler.valuesconversion.{GlobalValuesContext, LocalValuesContext}
import compiler.valuesconversion.LocalValuesContext.{KnownAndInitialized, KnownButUninitialized}

import java.nio.file.Path
import scala.collection.{SeqMap, mutable}


final class IRcorneGenerator(
                              typeVarsCtx: TypeVariablesContext,
                              proxyStore: ProxyStore,
                              typeCandidatesStore: TypeCandidatesStore,
                              closuresNamer: ClosuresNamer,
                              er: ErrorReporter,
                              statsCollectorOpt: Option[StatsCollector],
                              stdLibRootPath: Path,
                              srcRootForPkgMismatchCheckOpt: Option[Path]
                            ) extends CompilerStep[(List[Asts.Source], PackagesInfo), Program] {

  private type SeqMapBuilder[A, B] = mutable.Builder[(A, B), SeqMap[A, B]]

  private given CompilationStep = CompilationStep.IRcorneGeneration

  override def apply(input: (List[Asts.Source], PackagesInfo)): Program = {
    val (sources, packagesInfo) = input
    val programBuilder = Program.Builder(er, proxyStore)

    given List[Asts.Source] = sources

    given PackagesInfo = packagesInfo

    given GlobalValuesContext = programBuilder.globalValuesContext

    val globalScope = programBuilder.globalValuesContext.globalScope
    val allFunctionsB = SeqMap.newBuilder[(TypeIdentifier, FunctionDescriptor), Function]
    val allFieldsInitB = Map.newBuilder[TypeIdentifier, Map[FunOrVarId, (Iterable[RealInstr], IdValue)]]
    for (src <- sources) {
      checkPackageAndPosition(src)
      for (importStat <- src.imports) {
        checkImport(importStat, packagesInfo, src.pkgDeclOpt.map(_.nameParts))
      }
      val currentPackagePrefix = src.pkgDeclOpt.map(_.nameParts).getOrElse(List.empty)
      val sealedInterfaceDefs = mutable.ListBuffer.empty[(List[String], Asts.SealedInterfaceDef)]
      val sealedInterfaceSubtypes = mutable.Map.empty[TypeIdentifier, mutable.LinkedHashSet[TypeIdentifier]]

      def registerForSupertypes(typeId: TypeIdentifier, directSupertypeTrees: List[Asts.NamedTypeTree])(using importsCtx: ImportsContext): Unit = {
        for (superT <- directSupertypeTrees) {
          val superTId = importsCtx.applyImports(superT.name)
          sealedInterfaceSubtypes.getOrElseUpdate(superTId, mutable.LinkedHashSet.empty).addOne(typeId)
        }
      }

      for (df <- src.defs) {
        val typeId = TypeIdentifier(currentPackagePrefix, df.name)

        given FunctionInfo = FunctionInfo(currentPackagePrefix, None)

        df match {
          case df@Asts.InterfaceDef(_, typeParamTrees, functionTrees, directSupertypeTrees, visibility) =>

            given ImportsContext = createImportsCtx(src, Some(df))

            given collection.Map[FunOrVarId, Field] = Map.empty

            val interfaceSigScope = Scope.nestedInside(globalScope, df)
            val thisValue = interfaceSigScope.newParam(ThisId, df.getPosition)
            interfaceSigScope.getLocalValuesContextUnsafe.saveNewLocal(ThisId, thisValue, interfaceSigScope, ReassigPermission.Val, None)
            val (typeParams, fullTypeParamsCtx) = processTypeParamsAccumulating(TypeParamsContext.empty, typeParamTrees) {
              convertTypeTypeParam(_, interfaceSigScope)
            }

            given TypeParamsContext = fullTypeParamsCtx

            val supertypesRaw = directSupertypeTrees.map(mkNamedType(_, interfaceSigScope))
            val allSupertypes = if typeId == StdLib.anyObjTypeId then supertypesRaw else extendWithAnyObj(supertypesRaw)
            val noFunctionsSig = InterfaceSignature(typeId, typeParams, Map.empty, allSupertypes, visibility, interfaceSigScope, df.getPosition)
            val functionsMap = collectFunctions(df, noFunctionsSig, globalScope, allFunctionsB)(using Map.empty)
            val funcs = createIdToSigMapAndCheckBodyExists(functionsMap, typeId, ownerIsAbstractType = true)
            val sig = noFunctionsSig.copy(functions = funcs)
            programBuilder.saveSignature(sig)

          case df@Asts.ObjectDef(_, functionTrees, directSupertypeTrees, visibility) =>

            given ImportsContext = createImportsCtx(src, Some(df))

            given TypeParamsContext = TypeParamsContext.empty

            given collection.Map[FunOrVarId, Field] = Map.empty

            val objSigScope = Scope.nestedInside(globalScope, df)
            val thisValue = objSigScope.newParam(ThisId, df.getPosition)
            objSigScope.getLocalValuesContextUnsafe.saveNewLocal(ThisId, thisValue, objSigScope, ReassigPermission.Val, None)
            val noFunctionsSig = ObjectSignature(typeId, Map.empty,
              extendWithAnyObj(directSupertypeTrees.map(mkNamedType(_, objSigScope))),
              visibility, objSigScope, df.getPosition)
            val functionsMap = collectFunctions(df, noFunctionsSig, globalScope, allFunctionsB)(using Map.empty)
            val funcs = createIdToSigMapAndCheckBodyExists(functionsMap, typeId, ownerIsAbstractType = false)
            val sig = noFunctionsSig.copy(functions = funcs)
            programBuilder.saveSignature(sig)

          case df@Asts.ClassDef(_, typeParamTrees, paramTrees, encapsulatedFieldTrees, functionTrees, directSupertypeTrees, visibility) =>

            given ImportsContext = createImportsCtx(src, Some(df))

            given FunctionInfo = FunctionInfo(currentPackagePrefix, None)

            val classSigScope = Scope.nestedInside(globalScope, df)
            val thisValue = classSigScope.newParam(ThisId, df.getPosition)
            classSigScope.getLocalValuesContextUnsafe.saveNewLocal(ThisId, thisValue, classSigScope, ReassigPermission.Val, None)
            val (typeParams, fullTypeParamsCtx) = processTypeParamsAccumulating(TypeParamsContext.empty, typeParamTrees) {
              convertTypeTypeParam(_, classSigScope)(using Map.empty)
            }

            given TypeParamsContext = fullTypeParamsCtx

            val constructorParams = mutable.LinkedHashMap.empty[FunOrVarId, ConstructorParam]
            val allFieldIds = mutable.Set.empty[FunOrVarId]
            val fieldInitializersB = Map.newBuilder[FunOrVarId, (Iterable[RealInstr], IdValue)]

            def saveAndCheckFieldId(fldId: FunOrVarId, posOpt: Option[Position]): Unit = {
              if (!allFieldIds.add(fldId)) {
                reportError(s"a field named $fldId has already been declared in class $typeId", posOpt)
              }
            }

            var alreadySeenDefault = false
            var alreadyReportedMissingDefault = false
            for ((paramTree, initTreeOpt) <- paramTrees) {
              val paramId = paramTree.paramId
              saveAndCheckFieldId(paramId, paramTree.getPosition)
              val paramType = mkType(paramTree.paramTypeTree, classSigScope)(using Map.empty)
              mustNotBeUnit(paramType, paramTree.getPosition)
              val paramVal = classSigScope.newParam(paramId, paramTree.getPosition)
              val initOpt = initTreeOpt.flatMap(generateFormula(_, classSigScope, s"default value of $paramId")(using None, Map.empty))
              paramTree match {
                case Asts.VarParam(paramId, paramTypeTree) =>
                  constructorParams(paramId) = ReassignableField(paramId, paramType, paramVal, initOpt)
                case param: (Asts.SimpleParam | Asts.ValParam | Asts.PublicParam) =>
                  val isPublishedAsMethod = param.isInstanceOf[Asts.PublicParam]
                  constructorParams(paramId) = param match {
                    case Asts.SimpleParam(_, paramTypeTree) => NonFieldConstructorParam(paramId, paramType, paramVal, initOpt)
                    case _ => StableField(paramId, paramType, paramVal, isPublishedAsMethod, initOpt)
                  }
              }
              classSigScope.getLocalValuesContextUnsafe.saveNewLocal(paramId, paramVal, classSigScope, ReassigPermission.Val, Some(paramType))
              initOpt.foreach { init =>
                fieldInitializersB.addOne(paramId, FormulasCompilation.convertFormulaToIR(init, classSigScope, proxyStore, initTreeOpt, ResolTargetsHandlingMode.Keep)(_ => ()))
              }
              if (alreadySeenDefault && !alreadyReportedMissingDefault && initOpt.isEmpty) {
                er.reportError(s"missing default value for parameter $paramId, as it is preceded with a parameter with a default value", paramTree.getPosition)
                alreadyReportedMissingDefault = true
              }
              alreadySeenDefault |= initOpt.isDefined
            }
            val encapsulatedFields = mutable.LinkedHashMap.empty[FunOrVarId, Field]
            for (fldDf@Asts.EncapsulatedFieldDef(fieldId, fieldTypeTreeOpt, initTree, isReassignable) <- encapsulatedFieldTrees) {
              saveAndCheckFieldId(fieldId, fldDf.getPosition)
              val fieldType = fieldTypeTreeOpt match {
                case Some(fieldTypeTree) => mkType(fieldTypeTree, classSigScope)(using Map.empty)
                case None => typeVarsCtx.newTypeVariable(fieldId, None, None, fullTypeParamsCtx, fldDf.getPosition, ignoreRefinementOnResolve = isReassignable)
              }
              val paramVal = classSigScope.newParam(fieldId, fldDf.getPosition)
              classSigScope.getLocalValuesContextUnsafe.saveNewLocal(fieldId, paramVal, classSigScope, ReassigPermission.Val, Some(fieldType))
              val initOpt = generateFormula(initTree, classSigScope, s"initializer of field $fieldId", allowWrappedInstr = true)(using None, Map.empty)
              encapsulatedFields.put(fieldId,
                if isReassignable then ReassignableField(fieldId, fieldType, paramVal, initOpt)
                else StableField(fieldId, fieldType, paramVal, isPublishedAsMethod = false, initOpt)
              )
              initOpt.foreach { init =>
                fieldInitializersB.addOne(fieldId, FormulasCompilation.convertFormulaToIR(init, classSigScope, proxyStore, Some(fldDf.initValue), ResolTargetsHandlingMode.Keep)(_ => ()))
              }
            }
            allFieldsInitB.addOne(typeId, fieldInitializersB.result())
            val noFunctionsSig = ClassSignature(typeId, typeParams,
              SeqMap.from(constructorParams),
              SeqMap.from(encapsulatedFields),
              Map.empty,
              extendWithAnyObj(directSupertypeTrees.map(mkNamedType(_, classSigScope)(using Map.empty))),
              visibility, classSigScope, df.getPosition
            )
            val functionsMap = collectFunctions(df, noFunctionsSig, globalScope, allFunctionsB)(using constructorParams.filter(_._2.isInstanceOf[Field]) ++ encapsulatedFields)
            val targetsToResolve = generateFieldsAccessors(typeId, df, constructorParams ++ encapsulatedFields, functionsMap, globalScope, computeThisType(noFunctionsSig), allFunctionsB)
            val funcs = createIdToSigMapAndCheckBodyExists(functionsMap, typeId, ownerIsAbstractType = false)
            val classSig = noFunctionsSig.copy(functions = funcs)
            for ((fldTarget, callTarget, accessorSig, tpe) <- targetsToResolve) {
              fldTarget.resolve(classSig, tpe)
              callTarget.resolve(classSig, accessorSig, tpe)
              proxyStore.saveAccessorProxy(classSig.id, accessorSig.functionName)
            }
            programBuilder.saveSignature(classSig)

          case df: Asts.SealedInterfaceDef =>
            given ImportsContext = createImportsCtx(src, Some(df))

            sealedInterfaceDefs.addOne(currentPackagePrefix, df)
            registerForSupertypes(typeId, df.directSupertypes)

          case df@Asts.DataClassDef(_, typeParamTrees, fieldTrees, functionTrees, directSupertypeTrees, visibility) =>

            given importsCtx: ImportsContext = createImportsCtx(src, Some(df))

            val dataclassSigScope = Scope.nestedInside(globalScope, df)
            val thisValue = dataclassSigScope.newParam(ThisId, df.getPosition)
            dataclassSigScope.getLocalValuesContextUnsafe.saveNewLocal(ThisId, thisValue, dataclassSigScope, ReassigPermission.Val, None)
            val (typeParams, fullTypeParamsCtx) = processTypeParamsAccumulating(TypeParamsContext.empty, typeParamTrees) {
              convertTypeTypeParam(_, dataclassSigScope)(using Map.empty)
            }

            given TypeParamsContext = fullTypeParamsCtx

            val stableFields = mutable.LinkedHashMap.empty[FunOrVarId, Field.StableField]
            val fieldInitializersB = Map.newBuilder[FunOrVarId, (Iterable[RealInstr], IdValue)]
            for ((param, initTreeOpt) <- fieldTrees) {
              val paramId = param.paramId
              val fieldValue = dataclassSigScope.newParam(paramId, param.getPosition)
              val fieldType = mkType(param.paramTypeTree, dataclassSigScope)(using Map.empty)
              mustNotBeUnit(fieldType, param.getPosition)
              val initOpt = initTreeOpt.flatMap(generateFormula(_, dataclassSigScope, s"default initializer of field $paramId")(using None, Map.empty))
              stableFields(paramId) = StableField(paramId, fieldType, fieldValue, isPublishedAsMethod = true, initOpt)
              val idIsFresh = dataclassSigScope.getLocalValuesContextUnsafe.saveNewLocal(paramId, fieldValue, dataclassSigScope, ReassigPermission.Val, Some(fieldType))
              if (!idIsFresh) {
                reportError(s"a field with name $paramId has already been declared in data class $typeId", param.getPosition)
              }
              initOpt.foreach { init =>
                fieldInitializersB.addOne(paramId, FormulasCompilation.convertFormulaToIR(init, dataclassSigScope, proxyStore, initTreeOpt, ResolTargetsHandlingMode.Keep)(_ => ()))
              }
            }
            allFieldsInitB.addOne(typeId, fieldInitializersB.result())
            val noFunctionsSig = DataclassSignature(typeId, typeParams, SeqMap.from(stableFields), Map.empty,
              extendWithAnyObj(directSupertypeTrees.map(mkNamedType(_, dataclassSigScope)(using Map.empty))),
              visibility, dataclassSigScope, df.getPosition)
            val functionsMap = collectFunctions(df, noFunctionsSig, globalScope, allFunctionsB)(using stableFields)
            val targetsToResolve = generateFieldsAccessors(typeId, df, stableFields, functionsMap, globalScope, computeThisType(noFunctionsSig), allFunctionsB)
            val funcs = createIdToSigMapAndCheckBodyExists(functionsMap, typeId, ownerIsAbstractType = false)
            val dataclassSig = noFunctionsSig.copy(functions = funcs)
            for ((fldTarget, callTarget, accessorSig, tpe) <- targetsToResolve) {
              fldTarget.resolve(dataclassSig, tpe)
              callTarget.resolve(dataclassSig, accessorSig, tpe)
              proxyStore.saveAccessorProxy(dataclassSig.id, accessorSig.functionName)
            }
            programBuilder.saveSignature(dataclassSig)
            registerForSupertypes(typeId, directSupertypeTrees)

          case df@Asts.TypeAliasDef(_, typeParamTrees, paramTrees, rhsTrees, visibility, isOpaque) =>

            given ImportsContext = createImportsCtx(src, None)

            val typeAliasSigScope = Scope.nestedInside(globalScope, df)
            val (typeParams, fullTypeParamsCtx) = processTypeParamsAccumulating(TypeParamsContext.empty, typeParamTrees) {
              convertTypeTypeParam(_, typeAliasSigScope)(using Map.empty)
            }

            given TypeParamsContext = fullTypeParamsCtx

            val typeAliasParams = convertSimpleParams(paramTrees, typeAliasSigScope)
            val sig = TypeAliasSignature(typeId, typeParams, SeqMap.from(typeAliasParams),
              mkType(rhsTrees, typeAliasSigScope)(using Map.empty), visibility, isOpaque, typeAliasSigScope, df.getPosition)
            programBuilder.saveSignature(sig)

          case df@Asts.EffectDef(_, typeParamTrees, paramTrees, resumeTypeTreeOpt, visibility) =>

            given ImportsContext = createImportsCtx(src, None)
            
            val effectSigScope = Scope.nestedInside(globalScope, df)
            val (typeParams, fullTypeParamsCtx) = processTypeParamsAccumulating(TypeParamsContext.empty, typeParamTrees) {
              convertFunTypeParam(_, effectSigScope)(using Map.empty)
            }

            given TypeParamsContext = fullTypeParamsCtx
            
            val effectParams = convertSimpleParams(paramTrees, effectSigScope)
            val resumeType = resumeTypeTreeOpt match {
              case Some(resultTypeTree) => mkType(resultTypeTree, effectSigScope)(using Map.empty)
              case None => UnitType
            }
            val sig = EffectSignature(typeId, typeParams, SeqMap.from(effectParams), resumeType, visibility, effectSigScope, df.getPosition)
            programBuilder.saveEffect(sig)
        }
      }
      for ((pkgPrefix, df@Asts.SealedInterfaceDef(sealedInterfaceName, typeParamTrees, functionTrees, directSupertypeTrees, visibility)) <- sealedInterfaceDefs) {

        given FunctionInfo = FunctionInfo(currentPackagePrefix, None)

        given ImportsContext = createImportsCtx(src, Some(df))

        given collection.Map[FunOrVarId, Field] = Map.empty

        val sealedInterfaceId = TypeIdentifier(pkgPrefix, sealedInterfaceName)
        val sealedInterfaceSigScope = Scope.nestedInside(globalScope, df)
        val thisValue = sealedInterfaceSigScope.newParam(ThisId, df.getPosition)
        sealedInterfaceSigScope.getLocalValuesContextUnsafe.saveNewLocal(ThisId, thisValue, sealedInterfaceSigScope, ReassigPermission.Val, None)
        val (typeParams, fullTypeParamsCtx) = processTypeParamsAccumulating(TypeParamsContext.empty, typeParamTrees) {
          convertTypeTypeParam(_, sealedInterfaceSigScope)
        }

        given TypeParamsContext = fullTypeParamsCtx

        val subtypes = SeqSet(sealedInterfaceSubtypes.getOrElse(sealedInterfaceId, mutable.LinkedHashSet.empty))
        val noFunctionsSig = SealedInterfaceSignature(sealedInterfaceId, typeParams, Map.empty,
          extendWithAnyObj(directSupertypeTrees.map(mkNamedType(_, sealedInterfaceSigScope))),
          subtypes, visibility, sealedInterfaceSigScope, df.getPosition)
        val functionsMap = collectFunctions(df, noFunctionsSig, globalScope, allFunctionsB)(using Map.empty)
        val funcs = createIdToSigMapAndCheckBodyExists(functionsMap, sealedInterfaceId, ownerIsAbstractType = true)
        val sealedInterfaceSig = noFunctionsSig.copy(functions = funcs)
        programBuilder.saveSignature(sealedInterfaceSig)
      }
    }
    addCompanionObjectSignatures(programBuilder, globalScope)
    val program = programBuilder.build(allFunctionsB.result(), allFieldsInitB.result())
    for (tv <- globalScope.globalValuesCtx.getTypeVariables) {
      typeVarsCtx.saveTypeVariable(tv)
    }
    for ((objId, objVal) <- program.globalValuesContext.allObjects) {
      if (!program.objects.contains(objId)) {
        er.reportError(s"object not found: $objId", objVal.posOpt)
      }
    }
    mkIrcorneStats(program)
    er.displayAndTerminateIfErrors()
    program
  }

  private def convertSimpleParams(paramTrees: List[Asts.SimpleParam], sigScope: Scope)
                                 (using TypeParamsContext, FunctionInfo, ImportsContext, GlobalValuesContext): mutable.Map[FunOrVarId, (Type, NamedIdValue)] = {
    val typeAliasParams = mutable.LinkedHashMap.empty[FunOrVarId, (Type, NamedIdValue)]
    paramTrees.foreach {
      case param@Asts.SimpleParam(paramId, paramTypeTree) =>
        val paramValue = sigScope.newParam(paramId, param.getPosition)
        val paramType = mkType(paramTypeTree, sigScope)(using Map.empty)
        typeAliasParams(paramId) = (paramType, paramValue)
        sigScope.getLocalValuesContextUnsafe.saveNewLocal(paramId, paramValue, sigScope, ReassigPermission.Val, Some(paramType))
    }
    typeAliasParams
  }

  private def addCompanionObjectSignatures(programBuilder: Program.Builder, globalScope: Scope): Unit = {
    val globalValsCtx = globalScope.valuesCtx
    val companionObjects = mutable.ListBuffer.empty[TypeSignature]
    for ((tid, tSig) <- programBuilder.currentSignaturesView) {
      tSig match {
        case tSig: ObjectSignature =>
          val objVal = globalValsCtx.resolveObject(tid, tSig.declPosOpt)
          globalScope.unsafeDirectSaveType(objVal, tSig.toType(Map.empty))
        case tSig: UserInstantiableTypeSig =>
          val companionId = tid.asCompanionId
          val companionObjVal = globalValsCtx.resolveObject(companionId, tSig.declPosOpt)
          val companionType = NamedType(companionId, List.empty, List.empty)
          globalScope.unsafeDirectSaveType(companionObjVal, companionType)
          val constructorParams = tSig.constructorParams.values.toList
          val constructorsB = Map.newBuilder[FunctionDescriptor, FunctionSignature]
          var allOverloadsGenerated = false
          var paramsListSize = tSig.constructorParams.size
          while (!allOverloadsGenerated) {
            val constructorSigScope = Scope.nestedInsideNodeOpt(globalScope, None)
            val paramsInclThisB = SeqMap.newBuilder[NamedIdValue, Type]
            val predPartsB = List.newBuilder[Formula]
            val targetsToResolve = mutable.ListBuffer.empty[(InvocationTarget, Type)]
            paramsInclThisB.addOne(companionObjVal -> companionType)
            val (actualParams, defaultedParams) = constructorParams.splitAt(paramsListSize)
            val valsSubst = mutable.Map.empty[IdValue, Formula]
            for (cp <- actualParams) {
              val constructorParamVal = constructorSigScope.newParam(cp.id, cp.value.posOpt)
              val constructorParamType = cp.tpe.substitute(Map.empty, valsSubst)
              paramsInclThisB.addOne(constructorParamVal -> constructorParamType)
              valsSubst.put(cp.value, constructorParamVal)
              cp match {
                case cp: lang.Field.StableField if cp.isPublishedAsMethod =>
                  val itValue = globalValsCtx.globalCtx.itValue
                  val invkTarget = InvocationTarget(cp.id)
                  targetsToResolve.addOne(invkTarget, cp.tpe)
                  predPartsB.addOne(Equality(FunCall(itValue, invkTarget, List.empty, List.empty), constructorParamVal))
                case _ => ()
              }
            }
            for (cp <- defaultedParams) {
              val defaultInit = simplifyFormula(cp.defaultInitializerOpt.get.substitute(valsSubst))
              cp match {
                case cp: lang.Field.StableField if cp.isPublishedAsMethod =>
                  val itValue = globalValsCtx.globalCtx.itValue
                  val invkTarget = InvocationTarget(cp.id)
                  targetsToResolve.addOne(invkTarget, cp.tpe)
                  predPartsB.addOne(Equality(FunCall(itValue, invkTarget, List.empty, List.empty), defaultInit))
                case _ => ()
              }
              // TODO this could be optimized to avoid duplicating default value computations
              valsSubst.put(cp.value, defaultInit)
            }
            val predParts = predPartsB.result()
            val retTypeBase = tSig.toType(Map.empty, Map.empty)
            val retType = if predParts.isEmpty then retTypeBase else RefinedType(retTypeBase, predParts.reduceLeft(LogicalAnd(_, _)))
            val constructorSig = FunctionSignature(companionId, ConstructorFunId, tSig.typeParams.map(_.toFunTypeParamInfo),
              paramsInclThisB.result(), None, retType, constructorSigScope,
              FuncVisibility.Public, Overridability.Final, Purity.Pure, None, tSig.declPosOpt, isSyntheticAccessor = false)
            val constructorDescr = FunctionDescriptor(ConstructorFunId, constructorSig.paramsWithoutThis.size)
            constructorsB.addOne(constructorDescr -> constructorSig)
            paramsListSize -= 1
            allOverloadsGenerated = paramsListSize < 0 || constructorParams(paramsListSize).defaultInitializerOpt.isEmpty
          }
          val companionObjSig = ObjectSignature(companionId, constructorsB.result(), List.empty, TypeVisibility.Public, Scope.nestedInsideNodeOpt(globalScope, None), tSig.declPosOpt)
          companionObjects.addOne(companionObjSig)
        case _ => ()
      }
    }
    companionObjects.foreach(programBuilder.saveSignature)
  }

  private def createImportsCtx(source: Asts.Source, currTypeOpt: Option[Asts.TypeDefTree])
                              (using allSources: List[Asts.Source], packagesInfo: PackagesInfo): ImportsContext = {
    val typesDefInThisSource = source.defs.map(_.name).toSet
    val functionsDefInThisType = currTypeOpt.toSet.flatMap(_.functions.map(_.id))
    val typeImports = mutable.LinkedHashMap.empty[String, TypeIdentifier]
    val funcImports = mutable.LinkedHashMap.empty[FunOrVarId, (TypeIdentifier, FunOrVarId)]
    for (importStat <- source.imports) {
      importStat match {
        case Asts.TypeImportStat(imported, aliasOpt) =>
          val key = aliasOpt.getOrElse(imported.nonPrefixedId)
          if (typeImports.contains(key)) {
            reportError(s"$key conflicts with a previous import", importStat.getPosition)
          } else if (typesDefInThisSource.contains(key)) {
            reportError(s"$key conflicts with type $key defined in this file, use an import alias instead", importStat.getPosition)
          } else {
            typeImports.put(key, imported)
          }
        case Asts.FunctionsImportStat(receiverObj, importedFunctionsOrWildcard) =>
          val importedFunctions = importedFunctionsOrWildcard.getOrElse {
            for {
              pkgMap <- packagesInfo.get(receiverObj.prefixes).toList
              (_, df) <- pkgMap
              if df.isInstanceOf[Asts.EncapsulatedTypeDefTree]
              funDef <- df.asInstanceOf[Asts.EncapsulatedTypeDefTree].functions
            } yield funDef.id -> None
          }
          for ((funId, aliasOpt) <- importedFunctions) {
            val key = aliasOpt.getOrElse(funId)
            if (funcImports.contains(key)) {
              reportError(s"$key conflicts with a previous import", importStat.getPosition)
            } else if (!functionsDefInThisType.contains(key)) {
              funcImports.put(key, (receiverObj, funId))
            }
          }
      }
    }

    source.pkgDeclOpt.foreach { currPkgDecl =>
      // import types from this package
      val currPkgPrefix = source.pkgDeclOpt.map(_.nameParts).getOrElse(List.empty)
      for {
        // TODO can be optimized (by not traversing the whole list of files)
        s <- allSources
        if s.pkgDeclOpt.contains(currPkgDecl)
        df <- s.defs
      } {
        // prioritize explicit imports
        if (!typeImports.contains(df.name)) {
          typeImports.put(df.name, TypeIdentifier(currPkgPrefix, df.name))
        }
      }
    }

    for ((typeName, _) <- packagesInfo.getOrElse(StdLib.licorneCorePkgPrefix, List.empty)) {
      if (!typeImports.contains(typeName) && !typesDefInThisSource.contains(typeName)) {
        typeImports.put(typeName, TypeIdentifier(StdLib.licorneCorePkgPrefix, typeName))
      }
    }
    for ((fs, (ownerId, funId)) <- StdLib.automaticFuncImports) {
      if (!funcImports.contains(fs) && !functionsDefInThisType.contains(fs)) {
        funcImports.put(fs, (ownerId, funId))
      }
    }

    ImportsContext(SeqMap.from(typeImports), SeqMap.from(funcImports))
  }

  private def checkImport(importStat: Asts.ImportStat, packagesInfo: PackagesInfo, currPkgPrefixOpt: Option[List[String]]): Unit = {

    def locateType(tid: TypeIdentifier): Option[Asts.TopLevelDef] = {
      val TypeIdentifier(prefixes, nonPrefixedId, _) = tid
      val importStatPosOpt = importStat.getPosition
      packagesInfo.get(prefixes) match {
        case Some(pkgDefs) =>
          pkgDefs.get(nonPrefixedId) match {
            case someDef@Some(df) =>
              (currPkgPrefixOpt, df.visibility) match {
                case (_, TypeVisibility.Public) => ()
                case (_, TypeVisibility.FilePrivate) =>
                  (importStatPosOpt, df.getPosition) match {
                    case (Some(Position(currFile, _, _)), Some(Position(dfPos, _, _))) =>
                      if (currFile != dfPos) {
                        reportError(s"type $nonPrefixedId with visibility restricted to its defining file cannot be imported from here", importStatPosOpt)
                      }
                    case (None, _) =>
                      reportError(s"cannot check the importability of type $nonPrefixedId: missing position information on import statement", importStatPosOpt)
                    case (_, None) =>
                      reportError(s"cannot check the importability of type $nonPrefixedId: missing position information on its definition", importStatPosOpt)
                  }
                case (None, TypeVisibility.PkgPrivate(pkgPrefix)) =>
                  reportError(s"type $nonPrefixedId with visibility restricted to package ${pkgPrefix.mkString(".")} cannot be imported from the default package", importStatPosOpt)
                case (Some(currPkgPrefix), TypeVisibility.PkgPrivate(pkgPrefix)) =>
                  if (!currPkgPrefix.startsWith(pkgPrefix)) {
                    reportError(s"type $nonPrefixedId with visibility restricted to package ${pkgPrefix.mkString(".")} cannot be imported from package ${currPkgPrefix.mkString(".")}", importStatPosOpt)
                  }
              }
              someDef
            case None =>
              reportError(s"type not found: $tid", importStatPosOpt)
              None
          }
        case None =>
          reportError(s"package not found: ${prefixes.mkString(".")}", importStatPosOpt)
          None
      }
    }

    importStat match {
      case Asts.FunctionsImportStat(tid, funIdsWithAliasOpt) =>
        for {
          funIdsWithAlias <- funIdsWithAliasOpt
          (funId, aliasOpt) <- funIdsWithAlias
        } {
          locateType(tid) match {
            case Some(df: Asts.ObjectDef) =>
              if (!df.functions.exists(_.id == funId)) {
                reportError(s"method $funId not found in type ${df.name}", importStat.getPosition)
              }
            case Some(df) =>
              reportError(s"${df.name} is not an object", importStat.getPosition)
            case None =>
              // already reported
              ()
          }
        }
      case Asts.TypeImportStat(tid, aliasOpt) =>
        locateType(tid)
    }
  }

  private def checkPackageAndPosition(source: Asts.Source): Unit = srcRootForPkgMismatchCheckOpt.foreach { srcRoot =>
    source.getPosition match {
      case None if source.defs.isEmpty => ()
      case None =>
        warn(s"missing positioning information for source starting with definition of type ${source.defs.head.name}", None)
      case Some(pos) =>
        val pkgAccordingToPos = pathToPkgPrefix(Path.of(pos.srcCodeProviderName), if pos.isStdLib then stdLibRootPath else srcRoot)
        val declaredPkg = source.pkgDeclOpt match {
          case Some(pkgDecl) => pkgDecl.nameParts
          case None => List.empty
        }
        if (declaredPkg != pkgAccordingToPos) {
          val maybeHintMsgPart = if (pkgAccordingToPos.contains("..")) "" else s" (it would match package ${pkgAccordingToPos.mkString(".")})"
          warn(s"file position ${pos.srcCodeProviderName} does not match its declared package ${declaredPkg.mkString(".")}" ++ maybeHintMsgPart, Some(pos))
        }
    }
  }

  private def pathToPkgPrefix(p: Path, root: Path): List[String] = {
    val lsb = List.newBuilder[String]
    root.relativize(p).iterator().forEachRemaining(pp => lsb.addOne(pp.toString))
    val ls = lsb.result()
    if ls.isEmpty then ls else ls.init
  }

  private def generateFieldsAccessors(
                                       classId: TypeIdentifier,
                                       fieldsOwner: Asts.TypeDefTree,
                                       fields: Iterable[(FunOrVarId, ConstructorParam)],
                                       functionsMap: mutable.SeqMap[FunctionDescriptor, (FunctionSignature, Function)],
                                       globalScope: Scope,
                                       thisType: Type,
                                       allFunctionsCollector: SeqMapBuilder[(TypeIdentifier, FunctionDescriptor), IRcorne.Function]
                                     ): Iterable[(FieldResolutionTarget, InvocationTarget, FunctionSignature, Type)] = {
    val targetsToResolve = mutable.ListBuffer.empty[(FieldResolutionTarget, InvocationTarget, FunctionSignature, Type)]
    val accessorsSubst = mutable.Map.empty[IdValue, IdValue => FunCall]
    fields.foreach {
      case (_, fld@StableField(fieldId, fieldType, fieldVal, isPublishedAsMethod, defaultInitializerOpt)) =>
        val accessorVisibility = if isPublishedAsMethod then FuncVisibility.Public else FuncVisibility.Private
        val accessorDescr = FunctionDescriptor(fieldId, 0)
        functionsMap.get(accessorDescr) match {
          case Some(funSig, funScope) =>
            // TODO maybe we can accept that the user overwrites this method?
            if (isPublishedAsMethod) {
              er.reportError(s"parameterless method ${funSig.functionName} conflicts with $accessorVisibility compiler-generated accessor of field $fieldId", funSig.declPosOpt)
            }
          case None =>
            val syntheticFunSigScope = Scope.nestedInside(globalScope, fieldsOwner)
            val thisValue = syntheticFunSigScope.newParam(ThisId, fieldsOwner.getPosition)
            val accessorRetType = fieldType.substitute(Map.empty, accessorsSubst.mapVals(_.apply(thisValue)))
            val syntheticFunSig = FunctionSignature(classId, fieldId, List.empty, SeqMap(thisValue -> thisType),
              precondOpt = None, accessorRetType, syntheticFunSigScope, accessorVisibility, Overridability.Final, Purity.Pure, None, fieldsOwner.getPosition, isSyntheticAccessor = true)
            val syntheticFuncBody = Scope.nestedInside(syntheticFunSigScope, fieldsOwner)
            val syntheticFunc = IRcorne.Function(classId, fld.id, Some(syntheticFuncBody))
            val retVal = syntheticFunSigScope.newIntermediate("ret")
            val resolTarget = FieldResolutionTarget(fieldId)
            syntheticFuncBody.instructions.addOne(FieldRead(retVal, thisValue, resolTarget))
            syntheticFuncBody.instructions.addOne(Return(retVal))
            functionsMap.put(accessorDescr, (syntheticFunSig, syntheticFunc))
            allFunctionsCollector.addOne(syntheticFunSig.ownerAndDescr -> syntheticFunc)
            val accessorInvkTarget = InvocationTarget(fld.id)
            accessorsSubst.put(fld.value, (thisVal: IdValue) => FunCall(thisVal, accessorInvkTarget, List.empty, List.empty))
            targetsToResolve.addOne(resolTarget, accessorInvkTarget, syntheticFunSig, accessorRetType)
        }
      case _ => ()
    }
    targetsToResolve
  }

  private def collectFunctions(
                                functionsProvider: Asts.TypeDefTree,
                                functionsProviderIncompleteSig: RuntimeTypeSignature,
                                globalScope: Scope,
                                allFunctionsB: SeqMapBuilder[(TypeIdentifier, FunctionDescriptor), IRcorne.Function]
                              )(using currImplicitFields: collection.Map[FunOrVarId, ConstructorParam], outerTypeParamsCtx: TypeParamsContext, importsCtx: ImportsContext, globalValsCtx: GlobalValuesContext): mutable.SeqMap[FunctionDescriptor, (FunctionSignature, IRcorne.Function)] = {
    val functions = mutable.LinkedHashMap.empty[FunctionDescriptor, (FunctionSignature, IRcorne.Function)]
    val functionOverloads = mutable.Map.empty[(FunOrVarId, Int), FunctionSignature]
    for (funDef <- functionsProvider.functions) {
      val ownerId = functionsProviderIncompleteSig.id

      given FunctionInfo = FunctionInfo(ownerId.prefixes, Some(funDef.id))

      val funSigScope = Scope.nestedInside(globalScope, funDef)
      val (convertedTypeParams, fullTypeParamsCtx) = processTypeParamsAccumulating(outerTypeParamsCtx, funDef.typeParams) {
        convertFunTypeParam(_, funSigScope)
      }

      given TypeParamsContext = fullTypeParamsCtx

      val paramsInclThis = mutable.LinkedHashMap.empty[NamedIdValue, Type]
      val (thisVal, thisScope) = functionsProvider match {
        case objDef@Asts.ObjectDef(_, functions, directSupertypes, _) =>
          (funSigScope.valuesCtx.resolveObject(functionsProviderIncompleteSig.id, objDef.getPosition), globalScope)
        case _ =>
          (funSigScope.newParam(ThisId, functionsProvider.getPosition), funSigScope)
      }
      val thisParamIsOmitted = funDef.params.headOption.forall(_.paramId != ThisId)
      if (thisParamIsOmitted) {
        val thisType = computeThisType(functionsProviderIncompleteSig)
        paramsInclThis(thisVal) = thisType
        funSigScope.getLocalValuesContextUnsafe.saveNewLocal(ThisId, thisVal, thisScope, ReassigPermission.Val, Some(thisType))
      } else {
        warn("receiver parameter can be omitted", funDef.getPosition)
      }
      var isFirst = true
      for (paramTree <- funDef.params) {
        if (funSigScope.getLocalValuesContextUnsafe.knows(paramTree.paramId)) {
          reportError(s"redefinition of parameter ${paramTree.paramId}", paramTree.getPosition)
        } else {
          val paramValue = funSigScope.newParam(paramTree.paramId, paramTree.getPosition)
          val paramType = paramTree match {
            case Asts.ThisParam(paramTypeTreeOpt) =>
              if (!isFirst) {
                reportError("receiver parameter should always be at the beginning of the parameters list", funDef.getPosition)
              }
              val expectedThisType = functionsProviderIncompleteSig.toType(Map.empty)
              paramTypeTreeOpt.map { paramTypeTree =>
                val actualThisType = mkType(paramTypeTree, funSigScope)
                // TODO see if we allow refined types on receiver
                if (actualThisType != expectedThisType) {
                  reportError(s"unexpected type for receiver parameter; expected was $expectedThisType (note that it may be omitted)", funDef.getPosition)
                }
                actualThisType
              }.getOrElse(expectedThisType)
            case paramTree: Asts.NonThisFunctionParam =>
              mkType(paramTree.paramTypeTree, funSigScope)
          }
          mustNotBeUnit(paramType, paramTree.getPosition)
          paramsInclThis(paramValue) = paramType
          val reassigPermission = if paramTree.isInstanceOf[Asts.VarParam] then ReassigPermission.Var else ReassigPermission.Val
          funSigScope.getLocalValuesContextUnsafe.saveNewLocal(paramTree.paramId, paramValue, funSigScope, reassigPermission, Some(paramType))
        }
        isFirst = false
      }
      val retType = funDef.optRetType match {
        case Some(retTypeTree) => mkType(retTypeTree, funSigScope)
        case None => PrimitiveType.UnitType
      }
      val funId = funDef.id
      val returnCollector = ReturnCollector.freshUniqueCollector
      val function = generateIRFunc(ownerId, funId, funDef.bodyOpt, funSigScope, returnCollector, funDef.getPosition)
      if (funDef.bodyIsPublished && returnCollector.getUniqueRet.isEmpty) {
        er.reportError(s"method $funId is not suitable for @${Keyword.Public} body, as I was unable to summarize it", funDef.getPosition)
      }
      if (funDef.bodyIsPublished && funDef.overridability == Overridability.Open) {
        er.reportError(s"@${Keyword.Public} is not allowed on ${Keyword.Open} methods", funDef.getPosition)
      }
      if (funDef.bodyIsPublished && funDef.purity != Purity.Pure) {
        er.reportError(s"only ${Keyword.Pure} methods can have a @${Keyword.Public} body", funDef.getPosition)
      }
      val precondFormulaOpt = funDef.optPrecond.flatMap(generateFormula(_, funSigScope, "precondition")(using None))
      val publicBodyOpt = returnCollector.getUniqueRet.filter(_ => funDef.bodyIsPublished)
      val sig = FunctionSignature(ownerId, funId, convertedTypeParams, SeqMap.from(paramsInclThis), precondFormulaOpt, retType,
        funSigScope, funDef.visibility, funDef.overridability, funDef.purity, publicBodyOpt.filter(_ => funDef.purity == Purity.Pure),
        funDef.getPosition, isSyntheticAccessor = false)
      val funDescr = sig.descriptor
      val paramsCnt = funDescr.paramsCnt
      functionOverloads.get(funId, paramsCnt) match {
        case Some(conflictingSig) =>
          val positionalInfo = conflictingSig.declPosOpt.map(" declared at " + _).getOrElse("")
          reportError(s"a function $funId with $paramsCnt parameters has already been declared in ${functionsProvider.description}: $conflictingSig" ++ positionalInfo, funDef.getPosition)
        case None =>
          functions(funDescr) = (sig, function)
          allFunctionsB.addOne(sig.ownerAndDescr -> function)
          functionOverloads.put((funId, paramsCnt), sig)
      }
      if (sig.isMain && !isValidParamsListForMain(sig.paramsWithoutThis.map(_._2).toList)) {
        reportError(s"bad signature for main method: expected an empty parameter list or an array of ${StdLib.stringTypeId}", sig.declPosOpt)
      }
      if (sig.isMain && !functionsProvider.isInstanceOf[Asts.ObjectDef]) {
        reportError("main methods are only allowed in objects", funDef.getPosition)
      }
    }
    functions
  }

  private def isValidParamsListForMain(paramsListWithoutRec: List[Type]): Boolean = paramsListWithoutRec match {
    case Nil | List(NamedType(StdLib.arrayTypeId, List(NamedType(StdLib.stringTypeId, Nil, Nil)), Nil)) => true
    case _ => false
  }

  private def computeThisType(funOwnerSig: TypeSignature) = {
    val subst = funOwnerSig.typeParams.map(tp => tp.tid -> NamedType(tp.tid, List.empty, List.empty)).toMap
    funOwnerSig.toType(subst)
  }

  private def createIdToSigMapAndCheckBodyExists(functionsMap: SeqMap[FunctionDescriptor, (FunctionSignature, IRcorne.Function)],
                                                 ownerId: TypeIdentifier, ownerIsAbstractType: Boolean): Map[FunctionDescriptor, FunctionSignature] = {
    val resultB = Map.newBuilder[FunctionDescriptor, FunctionSignature]
    for ((funDescr, (sig, func)) <- functionsMap) {
      val funPos = sig.declPosOpt
      resultB.addOne(sig.descriptor -> sig)
      if (ownerIsAbstractType) {
        if (sig.overridability == Overridability.Open && func.bodyOpt.isEmpty) {
          reportError(s"${Overridability.Open} method ${funDescr.funId} must have a body", funPos)
        }
      } else {
        sig.overridability match {
          case Overridability.Abstract =>
            reportError(s"method ${funDescr.funId} defined in non abstract type $ownerId must have a body", funPos)
          case Overridability.Final => ()
          case Overridability.Open =>
            reportError(s"method ${funDescr.funId} defined in non abstract type $ownerId cannot be ${Overridability.Open}", funPos)
        }
      }
    }
    resultB.result()
  }

  private def convertTypeTypeParam(typeParam: Asts.TypeParamWithVariance, scope: Scope)(using collection.Map[FunOrVarId, ConstructorParam], TypeParamsContext, FunctionInfo, ImportsContext, GlobalValuesContext): TypeTypeParamInfo = {
    val Asts.TypeParamWithVariance(tParamName, variance, upperBoundOpt, lowerBoundOpt) = typeParam
    TypeTypeParamInfo(TypeIdentifier(List.empty, tParamName), variance, upperBoundOpt.map(mkType(_, scope)), lowerBoundOpt.map(mkType(_, scope)))
  }

  private def convertFunTypeParam(typeParam: Asts.TypeParamWithoutVariance, scope: Scope)(using collection.Map[FunOrVarId, ConstructorParam], TypeParamsContext, FunctionInfo, ImportsContext, GlobalValuesContext): FunctionTypeParamInfo = {
    val Asts.TypeParamWithoutVariance(tParamName, upperBoundOpt, lowerBoundOpt) = typeParam
    FunctionTypeParamInfo(TypeIdentifier(List.empty, tParamName), upperBoundOpt.map(mkType(_, scope)), lowerBoundOpt.map(mkType(_, scope)))
  }

  private def generateIRFunc(
                              owner: TypeIdentifier,
                              funId: FunOrVarId,
                              bodyOpt: Option[Asts.Block],
                              funSigScope: Scope,
                              returnCollector: ReturnCollector,
                              posOpt: Option[Position]
                            )(using currImplicitFields: collection.Map[FunOrVarId, ConstructorParam], importsCtx: ImportsContext, typeParamsCtx: TypeParamsContext, globalValsCtx: GlobalValuesContext): IRcorne.Function = bodyOpt match {
    case Some(body) =>
      val funScope = Scope.nestedInside(funSigScope, body)
      for (stat <- body.stats) {
        generateIR(stat, funScope, newScopeIfBlock = false)(using None, currImplicitFields, returnCollector, FunctionInfo(owner.prefixes, Some(funId)), IRGenTryContext.empty)
      }
      IRcorne.Function(owner, funId, Some(funScope))
    case None =>
      IRcorne.Function(owner, funId, None)
  }

  private def generateIR(stat: Asts.Statement, currScope: Scope, newScopeIfBlock: Boolean)
                        (using currItVal: CurrentItVal, currImplicitFields: collection.Map[FunOrVarId, ConstructorParam], returnCollector: ReturnCollector, currFuncInfo: FunctionInfo,
                         tryCtx: IRGenTryContext, typeParamsCtx: TypeParamsContext, importsCtx: ImportsContext, globalValsCtx: GlobalValuesContext): Unit = {
    currScope.getLocalValuesContextUnsafe.reportHasExitedIfNeeded(er, stat.getPosition)
    if (currScope.getLocalValuesContextUnsafe.hasExited) {
      currScope.saveInstr(Unreachable(), stat)
      return
    }

    stat match {

      case expr: Asts.Expr =>
        val resultValue = currScope.newIntermediate("dummy")
        generateIRExpr(resultValue, expr, currScope)(using IfGenerationMode.AcceptMissingElse)

      case block@Asts.Block(stats) =>
        val blockScope = if (newScopeIfBlock) {
          val sc = Scope.nestedInside(currScope, block)
          currScope.saveInstr(sc, block)
          sc
        } else currScope
        for (stat <- stats) {
          generateIR(stat, blockScope, newScopeIfBlock = true)
        }

      case localDef@Asts.LocalDef(localName, typeAnnotTreeOpt, rhsOpt, reassigPermission) =>
        val typeAnnotOpt = typeAnnotTreeOpt.map(mkType(_, currScope))
        typeAnnotOpt.foreach {
          case UnitType =>
            warn(s"value of type $UnitType", localDef.getPosition)
          case _ => ()
        }
        val localValsCtx = currScope.getLocalValuesContextUnsafe
        if (localValsCtx.knows(localName)) {
          reportError(s"$localName is already defined in this scope", stat.getPosition)
        } else rhsOpt match {
          case Some(rhs) =>
            generateIR(localDef.copy(rhsOpt = None).withDesugaringSource(localDef), currScope, newScopeIfBlock)
            generateIR(Asts.VarAssig(Asts.VariableRef(localName).withDesugaringSource(localDef), typeAnnotTreeOpt, rhs)
              .withDesugaringSource(localDef), currScope, newScopeIfBlock)
          case None =>
            localValsCtx.saveNewLocal(localName, None, currScope, reassigPermission, typeAnnotOpt)
            typeAnnotOpt.foreach { typeAnnot =>
              val localDecl = LocalDecl(localName, typeAnnot)
              currScope.saveInstr(localDecl, localDef)
              localValsCtx.valueOf(localName).setDeclInfo(localDecl)
            }
            localDef.getPosition.foreach { pos =>
              if (localValsCtx.valueOf(localName).declInfoOpt.isEmpty) {
                localValsCtx.valueOf(localName).setDeclInfo(pos)
              }
            }
        }

      case assig@Asts.VarAssig(varRefTree@Asts.VariableRef(lhsLocalId), typeAnnotTreeOpt, rhsTree) if !currScope.getLocalValuesContextUnsafe.knows(lhsLocalId) =>
        currImplicitFields.get(lhsLocalId) match {
          case Some(_) =>
            val thisSel = Asts.Select(Asts.ThisRef().withDesugaringSource(varRefTree), lhsLocalId).withDesugaringSource(varRefTree)
            generateIR(Asts.VarAssig(thisSel, typeAnnotTreeOpt, rhsTree).withDesugaringSource(assig), currScope, newScopeIfBlock)
          case None =>
            reportError(s"unknown variable: $lhsLocalId", stat.getPosition)
        }

      case assig@Asts.VarAssig(Asts.VariableRef(lhsLocalId), typeAnnotTreeOpt, rhsTree) =>
        val varIsReassignable = currScope.getLocalValuesContextUnsafe.isReassignableOrUnknown(lhsLocalId)
        if (!varIsReassignable && currScope.getLocalValuesContextUnsafe.valueOf(lhsLocalId).isInstanceOf[KnownAndInitialized]) {
          reportError(s"illegal reassignment of value $lhsLocalId", assig.getPosition)
        }
        val typeAnnotOpt = typeAnnotTreeOpt.map(mkType(_, currScope))
        val newValue = {
          if varIsReassignable then currScope.getLocalValuesContextUnsafe.valueOf(lhsLocalId) match {
            case vqr@KnownAndInitialized(_, defScope, _, _) =>
              defScope.newVar(lhsLocalId, vqr.declOpt, None, assig.getPosition)
            case vqr@KnownButUninitialized(_, defScope, _, _) =>
              defScope.newVar(lhsLocalId, vqr.declOpt, None, assig.getPosition)
            case _ => currScope.newVar(lhsLocalId, currScope.getLocalValuesContextUnsafe.valueOf(lhsLocalId).declOpt, None, assig.getPosition)
          } else currScope.newVal(lhsLocalId, assig.getPosition)
        }
        generateIRExpr(newValue, rhsTree, currScope)(using IfGenerationMode.RequireElseBranch)
        generateTypeCheckForAnnotIfAny(newValue, typeAnnotOpt, currScope, assig)
        currScope.getLocalValuesContextUnsafe.valueOf(lhsLocalId) match {
          case KnownAndInitialized(heapVarAddr: HeapVarIdValue, defScope, reassigStatus, _) =>
            currScope.saveInstr(HeapVarWrite(heapVarAddr, newValue), assig)
          case vqr =>
            currScope.getLocalValuesContextUnsafe.remap(lhsLocalId, newValue)
            typeAnnotOpt match {
              case Some(typeAnnot) if vqr.isInstanceOf[KnownButUninitialized] =>
                typeCandidatesStore.setUniqueCandidate(newValue, typeAnnot)
              case _ => ()
            }
        }

      case assig@Asts.VarAssig(Asts.Select(ownerTree, fieldId), typeAnnotTreeOpt, rhsTree) =>
        val ownerVal = currScope.newIntermediate(s"$fieldId'owner")
        generateIRExpr(ownerVal, ownerTree, currScope)(using IfGenerationMode.RequireElseBranch)
        val typeAnnotOpt = typeAnnotTreeOpt.map(mkType(_, currScope))
        val rhsVal = currScope.newIntermediate(fieldId.stringId)
        generateIRExpr(rhsVal, rhsTree, currScope)(using IfGenerationMode.RequireElseBranch)
        generateTypeCheckForAnnotIfAny(rhsVal, typeAnnotOpt, currScope, assig)
        currScope.saveInstr(FieldWrite(ownerVal, FieldResolutionTarget(fieldId), rhsVal), assig)

      case assig@Asts.VarAssig(lhs, typeAnnotOpt, rhs) =>
        reportError("assignment target is not valid", assig.getPosition)

      case Asts.VarModif(lhs@Asts.VariableRef(lhsLocalId), typeAnnot, rhs, op) =>
        generateIR(Asts.VarAssig(lhs, typeAnnot,
          Asts.BinaryOp(lhs, op, rhs).withDesugaringSource(stat)
        ).withDesugaringSource(stat), currScope, newScopeIfBlock)

      case Asts.VarModif(lhs@Asts.Select(Asts.ThisRef(), selected), typeAnnot, rhs, op) =>
        generateIR(Asts.VarAssig(lhs, typeAnnot,
          Asts.BinaryOp(lhs, op, rhs).withDesugaringSource(stat)
        ).withDesugaringSource(stat), currScope, newScopeIfBlock)

      case Asts.VarModif(lhs, typeAnnot, rhs, op) =>
        reportError(s"in-place mutation is only allowed on local variables and fields of owner $ThisId", stat.getPosition)

      case whileLoop@Asts.WhileLoop(condTree, bodyTree) =>
        val condScope = Scope.nestedInside(currScope, condTree)
        val bodyScope = Scope.nestedInside(condScope, bodyTree)
        val loopUpdatedVars = externalVarsAssignedIn(whileLoop).flatMap { varId =>
          currScope.getLocalValuesContextUnsafe.valueOf(varId) match {
            case KnownAndInitialized(value, defScope, _, _) =>
              val localDeclOpt = currScope.getLocalValuesContextUnsafe.valueOf(varId).declOpt
              Some(LoopVarData(varId, beforeLoopVal = value, inCondVal = defScope.newVar(varId, localDeclOpt, Some("loop-body-start"), bodyTree.getPosition),
                bodyLastVal = bodyScope.newVar(varId, localDeclOpt, Some("loop-body-end"), bodyTree.getPosition), defScope))
            case _ => None
          }
        }
        for (LoopVarData(id, beforeLoopVal, condVal, _, _) <- loopUpdatedVars) {
          condScope.getLocalValuesContextUnsafe.remap(id, condVal)
        }
        val condVal = currScope.newIntermediate("cond")
        generateIRExpr(condVal, condTree, condScope)(using IfGenerationMode.RequireElseBranch)
        if (condScope.hasExited) {
          reportError("condition evaluation cannot terminate", condTree.getPosition)
        }
        generateIR(bodyTree, bodyScope, newScopeIfBlock = false)
        if (bodyScope.hasExited) {
          warn("loop body always exits, should be an if statement", whileLoop.getPosition)
        }
        for (varData@LoopVarData(varId, beforeLoopVal, condVal, bodyLastVal, varDefScope) <- loopUpdatedVars if !beforeLoopVal.isInstanceOf[HeapVarIdValue]) {
          val bodyLastLocalVal = bodyScope.getLocalValuesContextUnsafe.valueOf(varId).asInstanceOf[KnownAndInitialized].value
          varData.variableEvolutionOpt = for {
            init <- proxyStore.developDeepIgnoreAccessorsOpt(beforeLoopVal)
            induct <- proxyStore.developDeepIgnoreAccessorsOpt(bodyLastLocalVal, acceptPhis = true)
          } yield VariableEvolution.computeFrom(init, induct, condVal)
          bodyScope.saveInstr(AssignVal(bodyLastVal, bodyLastLocalVal), bodyScope.instructions.lastOption.flatMap(_.getAstNodeOpt).getOrElse(whileLoop))
          proxyStore.saveProxy(bodyLastVal, bodyLastLocalVal)
          currScope.getLocalValuesContextUnsafe.remap(varId, condVal)
          proxyStore.saveLoopProxy(condVal, beforeLoopVal, bodyLastVal)
          for {
            p <- proxyStore.getIdValProxiesExpandingPhis(bodyLastLocalVal)
            if p.idValsDependencies.forall(_.definingScope.depth <= currScope.depth)
          } {
            p match {
              case p: LocalIdValue if p.id == varId => ()
              case _ =>
                typeCandidatesStore.addRelativeCandidate(condVal, p)
            }
          }
        }
        val loop = Loop(condScope, condVal, bodyScope, loopUpdatedVars)
        currScope.saveInstr(loop, whileLoop)

      case forLoop@Asts.CStyleForLoop(initStats, cond, stepStats, body) =>
        generateIR(Asts.Block(
          initStats :+ Asts.WhileLoop(cond, Asts.Block(
            body.stats ++ stepStats
          ).withDesugaringSource(forLoop)).withDesugaringSource(forLoop)
        ).withDesugaringSource(forLoop), currScope, newScopeIfBlock = true)

      case forLoop@Asts.ForeachLoop(elemVarTree@Asts.VariableRef(elemVarId), iteratedTree, bodyTree) =>
        val iteratorVarId = ForeachIteratorVarId()
        val elemVarDecl = Asts.LocalDef(elemVarId, None, Some(desugaredCall(Asts.VariableRef(iteratorVarId).withDesugaringSource(forLoop), StdLib.nextFunId, elemVarTree)), ReassigPermission.Val).withDesugaringSource(elemVarTree)
        bodyTree.stats = elemVarDecl :: bodyTree.stats
        generateIR(Asts.Block(List(
          Asts.LocalDef(iteratorVarId, None, Some(desugaredCall(iteratedTree, StdLib.autoIteratorFunId, forLoop)), ReassigPermission.Val).withDesugaringSource(forLoop),
          Asts.WhileLoop(
            desugaredCall(Asts.VariableRef(iteratorVarId).withDesugaringSource(forLoop), StdLib.hasNextFunId, forLoop),
            bodyTree
          ).withDesugaringSource(forLoop)
        )), currScope, newScopeIfBlock = true)
    }
  }

  private def desugaredCall(receiver: Expr, funId: FunOrVarId, desugaringSource: Asts.Ast): Expr = {
    Asts.Call(Asts.Select(receiver, funId).withDesugaringSource(desugaringSource), List.empty, List.empty).withDesugaringSource(desugaringSource)
  }

  private def generateTypeCheckForAnnotIfAny(
                                              rhsValue: IdValue,
                                              typeAnnotOpt: Option[Type],
                                              scope: Scope,
                                              astNode: Asts.Ast
                                            ): Unit = {
    typeAnnotOpt.foreach { typeAnnot =>
      scope.saveInstr(StaticTypeAssert(rhsValue, typeAnnot), astNode)
    }
  }

  private def generateIRExpr(
                              resultVal: IdValue,
                              expr: Asts.Expr,
                              currScope: Scope
                            )(using ifGenMode: IfGenerationMode, returnCollector: ReturnCollector, currItVal: CurrentItVal,
                              currImplicitFields: collection.Map[FunOrVarId, ConstructorParam], tryCtx: IRGenTryContext, typeParamsCtx: TypeParamsContext,
                              functionInfo: FunctionInfo, importsCtx: ImportsContext, globalValsCtx: GlobalValuesContext): Option[Formula] = {

    def recurseOnDesugared(desugaredExpr: Asts.Expr): Option[Formula] =
      generateIRExpr(resultVal, desugaredExpr.withDesugaringSource(expr), currScope)

    def recurseOnDesugaredToIfExpr(cond: Expr, thenBr: Expr, elseBr: Expr, desugaringSource: Asts.Ast): Option[Formula] =
      recurseOnDesugared(Asts.IfExpr(cond,
        Asts.Sequence(List.empty, thenBr).withDesugaringSource(desugaringSource),
        Asts.Sequence(List.empty, elseBr).withDesugaringSource(desugaringSource)
      ).withDesugaringSource(desugaringSource))

    def generateArgsList(argsTrees: List[Asts.Expr]): List[IdValue] = {
      val argsValsB = List.newBuilder[IdValue]
      for (argTree <- argsTrees) {
        val argVal = currScope.newIntermediate("arg")
        argsValsB.addOne(argVal)
        generateIRExpr(argVal, argTree, currScope)
      }
      argsValsB.result()
    }

    def generateUnaryWithProxy(operandTree: Asts.Expr, mkInstr: (operand: IdValue) => Instr, mkFormula: Formula => Formula): Option[Formula] = {
      val operandVal = currScope.newIntermediate("unaryop")
      generateIRExpr(operandVal, operandTree, currScope)
      currScope.saveInstr(mkInstr(operandVal), expr)
      val unopProxy = mkFormula(operandVal)
      Some(unopProxy)
    }

    def generateBinaryWithProxy(lhs: Asts.Expr, rhs: Asts.Expr, mkInstr: (lhs: IdValue, rhs: IdValue) => Instr, mkFormula: (Formula, Formula) => Formula, swapOperands: Boolean = false): Option[Formula] = {
      var lhsVal = currScope.newIntermediate("leftop")
      generateIRExpr(lhsVal, lhs, currScope)
      var rhsVal = currScope.newIntermediate("rightop")
      generateIRExpr(rhsVal, rhs, currScope)
      if (swapOperands) {
        val lhsBefore = lhsVal
        lhsVal = rhsVal
        rhsVal = lhsBefore
      }
      currScope.saveInstr(mkInstr(lhsVal, rhsVal), expr)
      Some(mkFormula(lhsVal, rhsVal))
    }

    val proxyOpt = expr match {
      case Asts.UnitLit() =>
        val unitVal = currScope.valuesCtx.globalCtx.unitVal
        currScope.saveInstr(AssignVal(resultVal, unitVal), expr)
        proxyStore.saveProxy(resultVal, unitVal)
        Some(unitVal)
      case Asts.IntLit(value) =>
        currScope.saveInstr(AssignIntConst(resultVal, value), expr)
        Some(IntConst(value))
      case Asts.DoubleLit(value) =>
        currScope.saveInstr(AssignDoubleConst(resultVal, value), expr)
        Some(DoubleConst(value))
      case Asts.CharLit(value) =>
        currScope.saveInstr(AssignCharConst(resultVal, value), expr)
        Some(CharConst(value))
      case Asts.BoolLit(value) =>
        currScope.saveInstr(AssignBoolConst(resultVal, value), expr)
        Some(BoolConst(value))
      case Asts.StringLit(value) =>
        currScope.saveInstr(AssignStringConst(resultVal, value), expr)
        Some(StringConst(value))
      case Asts.NullRef() =>
        val nullVal = currScope.valuesCtx.globalCtx.nullVal
        currScope.saveInstr(AssignVal(resultVal, nullVal), expr)
        proxyStore.saveProxy(resultVal, nullVal)
        Some(nullVal)
      case Asts.ArrayLiteral(elemTrees) =>
        val elemVals = elemTrees.map(_ => currScope.newIntermediate("arrelem"))
        for ((elemVal, elemTree) <- elemVals.zip(elemTrees)) {
          generateIRExpr(elemVal, elemTree, currScope)
        }
        currScope.saveInstr(MkArrayLiteral(resultVal, elemVals), expr)
        None
      case varRefTree@Asts.VariableRef(name) =>
        (currScope.getLocalValuesContextUnsafe.valueOf(name): @unchecked) match {
          case LocalValuesContext.Unknown(id) =>
            currImplicitFields.get(id) match {
              case Some(field) =>
                val thisSelect = Asts.Select(Asts.ThisRef().withDesugaringSource(varRefTree), id).withDesugaringSource(varRefTree)
                generateIRExpr(resultVal, thisSelect, currScope)
              case None =>
                reportError(s"not found: $id", varRefTree.getPosition)
                None
            }
          case LocalValuesContext.KnownButUninitialized(id, _, _, _) =>
            reportError(s"$id might not have been initialized", varRefTree.getPosition)
            None
          case KnownAndInitialized(heapAddr: HeapVarIdValue, defScope, reassigStatus, declarationTypeAnnotOpt) =>
            currScope.saveInstr(HeapVarRead(resultVal, heapAddr), expr)
            None
          case KnownAndInitialized(value, _, _, _) =>
            currScope.saveInstr(AssignVal(resultVal, value), expr)
            proxyStore.saveProxy(resultVal, value)
            Some(value)
        }
      case Asts.ThisRef() =>
        recurseOnDesugared(Asts.VariableRef(ThisId))
      case Asts.ItRef() if currItVal.isDefined =>
        val itVal = currItVal.get
        currScope.saveInstr(AssignVal(resultVal, itVal), expr)
        proxyStore.saveProxy(resultVal, itVal)
        Some(itVal)
      case Asts.ItRef() =>
        recurseOnDesugared(Asts.VariableRef(ItId))
      case objRef@Asts.ObjectRef(objectNameRaw) =>
        val objectName = importsCtx.applyImports(objectNameRaw)
        val objIdVal = currScope.valuesCtx.resolveObject(objectName, objRef.getPosition)
        currScope.saveInstr(AssignVal(resultVal, objIdVal), expr)
        proxyStore.saveProxy(resultVal, objIdVal)
        Some(objIdVal)
      case callTree@Asts.Call(objRef@Asts.ObjectRef(objectNameRaw), typeArgTrees, argTrees) =>
        val objectName = importsCtx.applyImports(objectNameRaw)
        // ASSUMPTION: C::companion.new always returns an object of type C
        proxyStore.saveKnownType(resultVal, objectName)
        generateIRExpr(resultVal, Asts.Call(
          Asts.Select(Asts.ObjectRef(objectName.asCompanionId).withDesugaringSource(objRef), ConstructorFunId).withDesugaringSource(objRef),
          typeArgTrees, argTrees).withDesugaringSource(callTree), currScope)
        None
      case callTree@Asts.Call(Asts.Select(receiverTree, funId), typeArgsTrees, argTrees) =>
        checkCallForbiddenMethods(funId, callTree)
        val receiverVal = currScope.newIntermediate("receiver")
        generateIRExpr(receiverVal, receiverTree, currScope)
        val typeArgs = typeArgsTrees.map(mkType(_, currScope))
        val argVals = generateArgsList(argTrees)
        val invkTarget = InvocationTarget(funId)
        val valuesSnapshot = currScope.getLocalValuesContextUnsafe.valuesSnapshot
        currScope.saveInstr(InvokeFunc(resultVal, receiverVal, invkTarget, typeArgs, argVals, valuesSnapshot), expr)
        Option.when(funId != ConstructorFunId)(FunCall(receiverVal, invkTarget, typeArgs, argVals))
      case callTree@Asts.Call(callee@Asts.VariableRef(funId), typeArgTrees, argTrees)
        if !currScope.getLocalValuesContextUnsafe.knows(funId) && currImplicitFields.get(funId).forall(_.hasAutoAccessor) =>
        checkCallForbiddenMethods(funId, callTree)
        findImplicitReceiverInImports(funId, currScope, callee.getPosition) match {
          case Some(receiverVal, targetFunId) =>
            val intermReceiverVal = currScope.newIntermediate("objalias")
            currScope.saveInstr(AssignVal(intermReceiverVal, receiverVal), expr)
            proxyStore.saveProxy(intermReceiverVal, receiverVal)
            val typeArgs = typeArgTrees.map(mkType(_, currScope))
            val argVals = generateArgsList(argTrees)
            val invkTarget = InvocationTarget(targetFunId)
            val valuesSnapshot = currScope.getLocalValuesContextUnsafe.valuesSnapshot
            currScope.saveInstr(InvokeFunc(resultVal, intermReceiverVal, invkTarget, typeArgs, argVals, valuesSnapshot), expr)
            Option.when(funId != ConstructorFunId)(FunCall(receiverVal, invkTarget, typeArgs, argVals))
          case None =>
            reportError(s"no receiver found for call to $funId", callTree.getPosition)
            None
        }
      case callTree@Asts.Call(calleeTree, typeArgTrees, argTrees) =>
        if (typeArgTrees.nonEmpty) {
          reportError("type arguments on closure invocation", callTree.getPosition)
        }
        val calleeVal = currScope.newIntermediate("callee")
        generateIRExpr(calleeVal, calleeTree, currScope)
        val target = ClosureTypingTarget()
        val args = generateArgsList(argTrees)
        currScope.saveInstr(InvokeClosure(resultVal, calleeVal, target, args), expr)
        Some(ClosureCall(calleeVal, target, args))
      case doExpr@Asts.DoExpr(capabilityTree, argTrees) =>
        val capabilityVal = currScope.newIntermediate("cap")
        generateIRExpr(capabilityVal, capabilityTree, currScope)
        val args = generateArgsList(argTrees)
        val valuesSnapshot = currScope.getLocalValuesContextUnsafe.valuesSnapshot
        currScope.saveInstr(InvokeEffect(resultVal, capabilityVal, args, valuesSnapshot), doExpr)
        None
      case Asts.UnaryOp(Operator.Minus, operandTree) =>
        generateUnaryWithProxy(operandTree, NumNeg(resultVal, _), Neg(_))
      case Asts.UnaryOp(Operator.ExclamationMark, operandTree) =>
        generateUnaryWithProxy(operandTree, LogicNeg(resultVal, _), LogicalNot(_))
      case Asts.UnaryOp(operator, operand) => throw AssertionError(s"unexpected $operator as unary operator")
      case binopTree@Asts.BinaryOp(lhsTree, Operator.Plus, rhsTree) =>
        generateBinaryWithProxy(lhsTree, rhsTree, Add(resultVal, _, _), Plus(_, _))
      case binopTree@Asts.BinaryOp(lhsTree, Operator.Minus, rhsTree) =>
        generateBinaryWithProxy(lhsTree, rhsTree, Sub(resultVal, _, _), (a, b) => Plus(a, Neg(b)))
      case binopTree@Asts.BinaryOp(lhsTree, Operator.Times, rhsTree) =>
        generateBinaryWithProxy(lhsTree, rhsTree, Mul(resultVal, _, _), Times(_, _))
      case binopTree@Asts.BinaryOp(lhsTree, Operator.Div, rhsTree) =>
        generateBinaryWithProxy(lhsTree, rhsTree, Div(resultVal, _, _), DivBy(_, _))
      case binopTree@Asts.BinaryOp(lhsTree, Operator.Modulo, rhsTree) =>
        generateBinaryWithProxy(lhsTree, rhsTree, Rem(resultVal, _, _), Modulo(_, _))
      case binopTree@Asts.BinaryOp(lhsTree, Operator.LessThan, rhsTree) =>
        generateBinaryWithProxy(lhsTree, rhsTree, Lt(resultVal, _, _), LessThan(_, _))
      case binopTree@Asts.BinaryOp(lhsTree, Operator.GreaterThan, rhsTree) =>
        generateBinaryWithProxy(lhsTree, rhsTree, Lt(resultVal, _, _), LessThan(_, _), swapOperands = true)
      case binopTree@Asts.BinaryOp(lhsTree, Operator.LessOrEq, rhsTree) =>
        generateBinaryWithProxy(lhsTree, rhsTree, Leq(resultVal, _, _), LessOrEq(_, _))
      case binopTree@Asts.BinaryOp(lhsTree, Operator.GreaterOrEq, rhsTree) =>
        generateBinaryWithProxy(lhsTree, rhsTree, Leq(resultVal, _, _), LessOrEq(_, _), swapOperands = true)
      case binopTree@Asts.BinaryOp(lhsTree, Operator.Equality, rhsTree) =>
        generateBinaryWithProxy(lhsTree, rhsTree, Equal(resultVal, _, _), Equality(_, _))
      case binopTree@Asts.BinaryOp(lhsTree, Operator.RefEquality, rhsTree) =>
        generateBinaryWithProxy(lhsTree, rhsTree, RefEqual(resultVal, _, _), RefEquality(_, _))
      case binopTree@Asts.BinaryOp(lhsTree, Operator.Inequality, rhsTree) =>
        recurseOnDesugared(Asts.UnaryOp(Operator.ExclamationMark,
          Asts.BinaryOp(lhsTree, Operator.Equality, rhsTree).withDesugaringSource(binopTree)
        ).withDesugaringSource(binopTree))
      case binopTree@Asts.BinaryOp(lhsTree, Operator.RefInequality, rhsTree) =>
        recurseOnDesugared(Asts.UnaryOp(Operator.ExclamationMark,
          Asts.BinaryOp(lhsTree, Operator.RefEquality, rhsTree).withDesugaringSource(binopTree)
        ).withDesugaringSource(binopTree))
      case binopTree@Asts.BinaryOp(lhsTree, Operator.And, rhsTree) =>
        recurseOnDesugaredToIfExpr(lhsTree,
          Asts.TypeAscription(rhsTree, Asts.PrimitiveTypeTree(BooleanType).withDesugaringSource(binopTree)).withDesugaringSource(binopTree),
          Asts.BoolLit(false).withDesugaringSource(binopTree),
          binopTree
        )
      case binopTree@Asts.BinaryOp(lhsTree, Operator.Or, rhsTree) =>
        recurseOnDesugaredToIfExpr(lhsTree,
          Asts.BoolLit(true).withDesugaringSource(binopTree),
          Asts.TypeAscription(rhsTree, Asts.PrimitiveTypeTree(BooleanType).withDesugaringSource(binopTree)).withDesugaringSource(binopTree),
          binopTree
        )
      case binopTree@Asts.BinaryOp(lhs, Operator.PlusPlus, rhs) =>
        recurseOnDesugared(Asts.Call(
          Asts.Select(lhs, StdLib.stringConcatFunId).withDesugaringSource(binopTree),
          List.empty,
          List(rhs)
        ).withDesugaringSource(binopTree))
      case binopTree@Asts.BinaryOp(lhs, operator, rhs) =>
        throw AssertionError(s"unexpected $operator as binary operator")
      case selectTree@Asts.Select(lhsTree, fieldId) =>
        val lhsVal = currScope.newIntermediate(fieldId.stringId)
        generateIRExpr(lhsVal, lhsTree, currScope)
        val unresolvedField = FieldResolutionTarget(fieldId)
        currScope.saveInstr(FieldRead(resultVal, lhsVal, unresolvedField), selectTree)
        Some(Select(lhsVal, unresolvedField))
      case typeTestTree@Asts.TypeTest(testedExprTree, Asts.NamedTypeTree(typeNameRaw, Nil, Nil)) =>
        val typeName = importsCtx.applyImports(typeNameRaw)
        generateUnaryWithProxy(testedExprTree, TypeTest(resultVal, _, typeName), TypePredicate(_, typeName))
      case typeTest@Asts.TypeTest(_, tpe) =>
        reportError(s"illegal type for dynamic type test: $tpe", typeTest.getPosition)
        None
      case ifExprTree@Asts.IfExpr(condTree, thenTree, elseTree) =>
        val condVal = currScope.newIntermediate("cond")
        generateIRExpr(condVal, condTree, currScope)
        val thenVal = currScope.newIntermediate("then")
        val elseVal = currScope.newIntermediate("else")
        val thenScope = Scope.nestedInside(currScope, thenTree)
        val elseScope = Scope.nestedInside(currScope, elseTree)
        val allAssignedVars = externalVarsAssignedIn(thenTree) ++ externalVarsAssignedIn(elseTree)
        for (varId <- allAssignedVars) {
          thenScope.getLocalValuesContextUnsafe.createShallowCopy(varId)
          elseScope.getLocalValuesContextUnsafe.createShallowCopy(varId)
        }
        generateIRExpr(thenVal, thenTree, thenScope)
        generateIRExpr(elseVal, elseTree, elseScope)
        val variablesB = List.newBuilder[DisjunctionVarData]
        variablesB.addOne(DisjunctionVarData(None, thenVal, elseVal, resultVal))
        for (varId <- allAssignedVars) {
          (thenScope.getLocalValuesContextUnsafe.valueOf(varId), elseScope.getLocalValuesContextUnsafe.valueOf(varId)) match {
            case (KnownAndInitialized(thenEndVal, _, _, _), KnownAndInitialized(elseEndVal, _, _, _))
              if !thenScope.hasExited && !elseScope.hasExited && !thenEndVal.isInstanceOf[HeapVarIdValue] && !elseEndVal.isInstanceOf[HeapVarIdValue]
            =>
              val joinVal = currScope.newVar(varId, currScope.getLocalValuesContextUnsafe.valueOf(varId).declOpt, Some("ifjoin"), ifExprTree.getPosition)
              variablesB.addOne(DisjunctionVarData(Some(varId), thenEndVal, elseEndVal, joinVal))
              currScope.getLocalValuesContextUnsafe.remap(varId, joinVal)
              proxyStore.saveProxy(joinVal, Phi(thenEndVal, elseEndVal))
            case (KnownAndInitialized(thenEndVal, _, _, _), _) if !thenScope.hasExited =>
              currScope.getLocalValuesContextUnsafe.remap(varId, thenEndVal)
            case (_, KnownAndInitialized(elseEndVal, _, _, _)) if !elseScope.hasExited =>
              currScope.getLocalValuesContextUnsafe.remap(varId, elseEndVal)
            case _ => ()
          }
        }
        currScope.saveInstr(Disjunction(condVal, thenScope, elseScope, variablesB.result()), ifExprTree)
        // retrieve info from lowering
        proxyStore.developDeepIgnoreAccessorsOpt(thenVal) match {
          case Some(BoolConst(true)) => Some(LogicalOr(condVal, elseVal))
          case _ => proxyStore.developDeepIgnoreAccessorsOpt(elseVal) match {
            case Some(BoolConst(false)) => Some(LogicalAnd(condVal, thenVal))
            case _ => None
          }
        }
      case missingElse@Asts.MissingElse() =>
        if (ifGenMode != IfGenerationMode.AcceptMissingElse) {
          reportError(s"missing ${Keyword.Else} branch in ${Keyword.If} expression", missingElse.getPosition)
        }
        generateIRExpr(resultVal, UnitLit().withDesugaringSource(missingElse), currScope)
      case tryWithTree@Asts.TryWith(capabilityId, bodyTree, effectTypeIdRaw, typeArgTrees, handlerArgIds, handlerTree) =>
        val effectId = importsCtx.applyImports(effectTypeIdRaw)
        val body = Scope.nestedInside(currScope, bodyTree)
        val handler = Scope.nestedInside(currScope, handlerTree)
        val typeArgs = typeArgTrees.map(mkType(_, currScope))
        val handlerArgs = handlerArgIds.map(handler.newParam(_, handlerTree.getPosition))
        val capabilityVal = body.newParam(capabilityId, tryWithTree.getPosition)
        body.getLocalValuesContextUnsafe.saveNewLocal(capabilityId, capabilityVal, body, ReassigPermission.Val, None)
        val bodyResVal = currScope.newIntermediate("bodyres")
        val handlerResVal = currScope.newIntermediate("handlerres")
        val varsAssignedInHandler = externalVarsAssignedIn(handlerTree)
        sendCapturedVariablesToHeap(varsAssignedInHandler, currScope, tryWithTree)
        val stackVarsAssignedInBody = externalVarsAssignedIn(bodyTree).diff(varsAssignedInHandler)
        for (varId <- stackVarsAssignedInBody) {
          body.getLocalValuesContextUnsafe.createShallowCopy(varId)
        }
        generateIRExpr(bodyResVal, bodyTree, body)(using ifGenMode, returnCollector, currItVal, currImplicitFields, IRGenTryContext(stackVarsAssignedInBody))
        for (arg <- handlerArgs) {
          handler.getLocalValuesContextUnsafe.saveNewLocal(arg.id, arg, handler, ReassigPermission.Val, None)
        }
        generateIRExpr(handlerResVal, handlerTree, handler)
        val tryVariablesB = List.newBuilder[TryVarData]
        for (varId <- stackVarsAssignedInBody) {
          val vqr = body.getLocalValuesContextUnsafe.valueOf(varId)
          val joinedVal = currScope.newVar(varId, vqr.declOpt, Some("tryjoin"), tryWithTree.getPosition)
          vqr.toOption.foreach { valueAtEndOfBody =>
            tryVariablesB.addOne(TryVarData(varId, List.empty, joinedVal))
          }
          currScope.getLocalValuesContextUnsafe.remap(varId, joinedVal)
        }
        val effectHandlerName = closuresNamer.mkEffectHandlerName(functionInfo.packagePrefix, functionInfo.funIdOpt.map(_.stringId))
        currScope.saveInstr(TryWithHandler(resultVal, capabilityVal, body, effectId, typeArgs, handlerArgs, handler, bodyResVal, handlerResVal, tryVariablesB.result(), effectHandlerName), tryWithTree)
        None
      case Asts.Sequence(stats, result) =>
        for (stat <- stats) {
          generateIR(stat, currScope, newScopeIfBlock = true)
        }
        generateIRExpr(resultVal, result, currScope)
      case conversionTree@Asts.Cast(inExprTree, Asts.NamedTypeTree(typeNameRaw, Nil, Nil)) if importsCtx.applyImports(typeNameRaw) == StdLib.charTypeId =>
        val inVal = currScope.newIntermediate("convertedval")
        generateIRExpr(inVal, inExprTree, currScope)
        currScope.saveInstr(Conversion(resultVal, inVal, StdLib.charType), conversionTree)
        None
      case castTree@Asts.Cast(castExprTree, Asts.NamedTypeTree(typeNameRaw, Nil, Nil)) =>
        val typeName = importsCtx.applyImports(typeNameRaw)
        generateIRExpr(resultVal, castExprTree, currScope)
        currScope.saveInstr(Cast(resultVal, typeName), castTree)
        None
      case conversionTree@Asts.Cast(inExprTree, targetTypeTree: Asts.PrimitiveTypeTree) =>
        val inVal = currScope.newIntermediate("convertedval")
        generateIRExpr(inVal, inExprTree, currScope)
        currScope.saveInstr(Conversion(resultVal, inVal, targetTypeTree.primitiveType), conversionTree)
        None
      case castTree@Asts.Cast(castExpr, tpe) =>
        reportError(s"illegal type for dynamic type test: $tpe", castTree.getPosition)
        None
      case hybridcast@Asts.HybridCast(castExpr) =>
        val castVal = currScope.newIntermediate("hcastval")
        generateIRExpr(castVal, castExpr, currScope)
        currScope.saveInstr(HybridCast(castVal), hybridcast)
        currScope.saveInstr(AssignVal(resultVal, castVal), hybridcast)
        None
      case ascriptionTree@Asts.TypeAscription(ascribedExpr, typeTree) =>
        val proxy = generateIRExpr(resultVal, ascribedExpr, currScope)
        currScope.saveInstr(StaticTypeAssert(resultVal, mkType(typeTree, currScope)), ascriptionTree)
        proxy
      case closureDefTree@Asts.ClosureDef(params, bodyTree) =>
        val closureParamsScope = Scope.nestedInside(currScope, bodyTree)
        val globalCtx = closureParamsScope.valuesCtx.globalCtx
        val paramValsAndTypesB = List.newBuilder[(ParamIdValue, Type)]
        for ((id, typeTreeOpt) <- params) {
          // TODO maybe keep position even when no type is provided
          val posOpt = typeTreeOpt.flatMap(_.getPosition).orElse(closureDefTree.getPosition)
          val paramVal = closureParamsScope.newParam(id, posOpt)
          val givenTypeOpt = typeTreeOpt.map(mkType(_, closureParamsScope))
          val tpe = givenTypeOpt.getOrElse(TypeVariable(id, None, None, typeParamsCtx, closureDefTree.getPosition)(globalCtx.saveTypeVariable))
          paramValsAndTypesB.addOne(paramVal -> tpe)
          closureParamsScope.getLocalValuesContextUnsafe.saveOrRemap(id, paramVal, closureParamsScope, ReassigPermission.Val, givenTypeOpt)
        }
        sendCapturedVariablesToHeap(externalVarsAssignedIn(bodyTree), currScope, closureDefTree)
        val paramValsAndTypes = paramValsAndTypesB.result()
        val closureBodyScope = Scope.nestedInside(closureParamsScope, closureDefTree)
        val retValCollector = ReturnCollector.freshUniqueCollector
        val isShorthandClosure = params.size == 1 && params.head._1 == ItId
        generateIR(bodyTree, closureBodyScope, newScopeIfBlock = false)(using Option.when(isShorthandClosure)(paramValsAndTypes.head._1), currImplicitFields, retValCollector, FunctionInfo(functionInfo.packagePrefix, functionInfo.funIdOpt))
        val knownPure = closureBodyScope.isObviouslyPure
        val uniqueRetOpt = retValCollector.getUniqueRet
        val closureName = closuresNamer.mkClosureName(functionInfo.packagePrefix, functionInfo.funIdOpt.map(_.stringId))
        currScope.saveInstr(MkClosure(resultVal, paramValsAndTypes, closureBodyScope, uniqueRetOpt, knownPure, closureName), closureDefTree)
        uniqueRetOpt.flatMap { closureRetVal =>
          val closure = PureClosureValue(paramValsAndTypes.map(_._1), closureRetVal, resultVal)
          proxyStore.saveClosureProxy(resultVal, closure)
          Option.when(knownPure)(closure)
        }
      case returnExpr@Asts.ReturnExpr(returnedTreeOpt) =>
        val retVal = currScope.newIntermediate("ret")
        returnedTreeOpt match {
          case Some(returnedTree) =>
            generateIRExpr(retVal, returnedTree, currScope)
            proxyStore.developDeepIgnoreAccessorsOpt(retVal, bypassPurityChecks = true) match {
              case Some(retValProxy) =>
                returnCollector.offerReturn(retValProxy)
              case None =>
                returnCollector.giveUp()
            }
          case None =>
            val unitVal = currScope.valuesCtx.globalCtx.unitVal
            currScope.saveInstr(AssignVal(retVal, unitVal), returnExpr)
            proxyStore.saveProxy(retVal, unitVal)
        }
        currScope.saveInstr(Return(retVal), returnExpr)
        currScope.getLocalValuesContextUnsafe.markHasExited()
        None
      case resumeExpr@Asts.ResumeExpr(resumedValTreeOpt) =>
        val resumeVal = currScope.newIntermediate("resume")
        resumedValTreeOpt match {
          case Some(resumeValTree) =>
            generateIRExpr(resumeVal, resumeValTree, currScope)
          case None =>
            val unitVal = globalValsCtx.unitVal
            currScope.saveInstr(AssignVal(resumeVal, unitVal), resumeExpr)
            proxyStore.saveProxy(resumeVal, unitVal)
        }
        currScope.saveInstr(Resume(resumeVal), resumeExpr)
        currScope.getLocalValuesContextUnsafe.markHasExited()
        None
      case panicTree@Asts.PanicExpr(msgTree) =>
        val msgVal = currScope.newIntermediate("msg")
        generateIRExpr(msgVal, msgTree, currScope)
        currScope.saveInstr(Panic(msgVal), panicTree)
        currScope.getLocalValuesContextUnsafe.markHasExited()
        None
    }
    if (!proxyStore.hasProxyFor(resultVal)) {
      // avoid resetting proxy when generateIRExpr is called recursively
      proxyStore.saveProxy(resultVal, proxyOpt)
    }
    proxyOpt
  }

  private def generateFormula(expr: Expr, currScope: Scope, positionDescr: String, allowWrappedInstr: Boolean = false)
                             (using currItVal: CurrentItVal, currImplicitFields: collection.Map[FunOrVarId, ConstructorParam], importsCtx: ImportsContext, typeParamsCtx: TypeParamsContext, funInfo: FunctionInfo, globalValsCtx: GlobalValuesContext): Option[Formula] = {

    given IfGenerationMode = IfGenerationMode.RequireElseBranch

    def generateFormula(expr: Expr, currScope: Scope): Option[Formula] = {

      def failIllegalConstruct(constructKindDescr: String): Option[Formula] = {
        er.reportError(s"illegal construct in $positionDescr: $constructKindDescr", expr.getPosition)
        None
      }

      expr match {
        case Asts.IntLit(value) => Some(IntConst(value))
        case Asts.DoubleLit(value) => Some(DoubleConst(value))
        case Asts.UnitLit() => failIllegalConstruct("unit literal")
        case Asts.CharLit(value) => Some(CharConst(value))
        case Asts.BoolLit(value) => Some(BoolConst(value))
        case Asts.StringLit(value) => Some(StringConst(value))
        case Asts.NullRef() => Some(currScope.valuesCtx.globalCtx.nullVal)
        case Asts.ArrayLiteral(elems) => failIllegalConstruct("array literal")
        case varRefTree@Asts.VariableRef(name) =>
          currScope.getLocalValuesContextOpt.flatMap(_.valueOf(name).toOption) match {
            case someVal@Some(_) => someVal
            case None =>
              currImplicitFields.get(name) match {
                case Some(_) =>
                  generateFormula(Asts.Select(Asts.ThisRef().withDesugaringSource(varRefTree), name).withDesugaringSource(varRefTree), currScope)
                case None =>
                  er.reportError(s"not found: $name", expr.getPosition)
                  None
              }
          }
        case Asts.ThisRef() => generateFormula(Asts.VariableRef(ThisId), currScope)
        case Asts.ItRef() => currItVal.orElse(generateFormula(Asts.VariableRef(ItId), currScope))
        case objRef@Asts.ObjectRef(objectNameRaw) =>
          val objectName = importsCtx.applyImports(objectNameRaw)
          Some(currScope.valuesCtx.resolveObject(objectName, objRef.getPosition))
        case Asts.TypeAscription(expr, tpe) => failIllegalConstruct("type ascription")
        case Asts.Call(callee, typeArgTrees, args) =>
          val receiverAndFunIdOpt = callee match {
            case objRef@Asts.ObjectRef(objectNameRaw) =>
              val objectName = importsCtx.applyImports(objectNameRaw)
              Some(currScope.valuesCtx.resolveObject(objectName.asCompanionId, objRef.getPosition), ConstructorFunId)
            case varRef@Asts.VariableRef(funId) if !currScope.getLocalValuesContextUnsafe.knows(funId) =>
              findImplicitReceiverInImports(funId, currScope, varRef.getPosition)
            case Asts.Select(lhs, funId) =>
              generateFormula(lhs, currScope).map(_ -> funId)
            case _ => None
          }
          receiverAndFunIdOpt match {
            case Some((receiverFormula, funId)) =>
              val typeArgs = typeArgTrees.map(mkType(_, currScope))
              val argFormulas = args.flatMap(generateFormula(_, currScope))
              if argFormulas.size == args.size then Some(FunCall(receiverFormula, InvocationTarget(funId), typeArgs, argFormulas))
              else None
            case None => for {
              calleeFormula <- generateFormula(callee, currScope)
              argFormulas <- args.foldRight(Option(List.empty[Formula])) { (arg, following) =>
                for {
                  following <- following
                  argFormula <- generateFormula(arg, currScope)
                } yield argFormula :: following
              }
            } yield ClosureCall(calleeFormula, ClosureTypingTarget(), argFormulas)
          }
        case Asts.UnaryOp(Operator.Minus, operand) =>
          for {
            opFormula <- generateFormula(operand, currScope)
          } yield Neg(opFormula)
        case Asts.UnaryOp(Operator.ExclamationMark, operand) =>
          for {
            opFormula <- generateFormula(operand, currScope)
          } yield LogicalNot(opFormula)
        case expr: Asts.UnaryOp => failIllegalConstruct(s"\"${expr.operator}\" operator")
        case Asts.BinaryOp(lhs, Operator.Plus, rhs) =>
          for {
            lhsFormula <- generateFormula(lhs, currScope)
            rhsFormula <- generateFormula(rhs, currScope)
          } yield Plus(lhsFormula, rhsFormula)
        case Asts.BinaryOp(lhs, Operator.Minus, rhs) =>
          for {
            lhsFormula <- generateFormula(lhs, currScope)
            rhsFormula <- generateFormula(rhs, currScope)
          } yield Plus(lhsFormula, Neg(rhsFormula))
        case Asts.BinaryOp(lhs, Operator.Times, rhs) =>
          for {
            lhsFormula <- generateFormula(lhs, currScope)
            rhsFormula <- generateFormula(rhs, currScope)
          } yield Times(lhsFormula, rhsFormula)
        case Asts.BinaryOp(lhs, Operator.Div, rhs) =>
          for {
            lhsFormula <- generateFormula(lhs, currScope)
            rhsFormula <- generateFormula(rhs, currScope)
          } yield DivBy(lhsFormula, rhsFormula)
        case Asts.BinaryOp(lhs, Operator.Modulo, rhs) =>
          for {
            lhsFormula <- generateFormula(lhs, currScope)
            rhsFormula <- generateFormula(rhs, currScope)
          } yield Modulo(lhsFormula, rhsFormula)
        case Asts.BinaryOp(lhs, Operator.Equality, rhs) =>
          for {
            lhsFormula <- generateFormula(lhs, currScope)
            rhsFormula <- generateFormula(rhs, currScope)
          } yield Equality(lhsFormula, rhsFormula)
        case Asts.BinaryOp(lhs, Operator.RefEquality, rhs) =>
          for {
            lhsFormula <- generateFormula(lhs, currScope)
            rhsFormula <- generateFormula(rhs, currScope)
          } yield RefEquality(lhsFormula, rhsFormula)
        case Asts.BinaryOp(lhs, Operator.Inequality, rhs) =>
          for {
            lhsFormula <- generateFormula(lhs, currScope)
            rhsFormula <- generateFormula(rhs, currScope)
          } yield LogicalNot(Equality(lhsFormula, rhsFormula))
        case Asts.BinaryOp(lhs, Operator.RefInequality, rhs) =>
          for {
            lhsFormula <- generateFormula(lhs, currScope)
            rhsFormula <- generateFormula(rhs, currScope)
          } yield LogicalNot(RefEquality(lhsFormula, rhsFormula))
        case Asts.BinaryOp(lhs, Operator.LessOrEq, rhs) =>
          for {
            lhsFormula <- generateFormula(lhs, currScope)
            rhsFormula <- generateFormula(rhs, currScope)
          } yield LessOrEq(lhsFormula, rhsFormula)
        case Asts.BinaryOp(lhs, Operator.GreaterOrEq, rhs) =>
          for {
            lhsFormula <- generateFormula(lhs, currScope)
            rhsFormula <- generateFormula(rhs, currScope)
          } yield LessOrEq(rhsFormula, lhsFormula)
        case Asts.BinaryOp(lhs, Operator.LessThan, rhs) =>
          import compiler.irs.ircorne.FormulasDsl.*
          for {
            lhsFormula <- generateFormula(lhs, currScope)
            rhsFormula <- generateFormula(rhs, currScope)
          } yield LessOrEq(lhsFormula + 1, rhsFormula)
        case Asts.BinaryOp(lhs, Operator.GreaterThan, rhs) =>
          import compiler.irs.ircorne.FormulasDsl.*
          for {
            lhsFormula <- generateFormula(lhs, currScope)
            rhsFormula <- generateFormula(rhs, currScope)
          } yield LessOrEq(rhsFormula + 1, lhsFormula)
        case Asts.BinaryOp(lhs, Operator.And, rhs) =>
          for {
            lhsFormula <- generateFormula(lhs, currScope)
            rhsFormula <- generateFormula(rhs, currScope)
          } yield LogicalAnd(lhsFormula, rhsFormula)
        case Asts.BinaryOp(lhs, Operator.Or, rhs) =>
          for {
            lhsFormula <- generateFormula(lhs, currScope)
            rhsFormula <- generateFormula(rhs, currScope)
          } yield LogicalOr(lhsFormula, rhsFormula)
        case expr: Asts.BinaryOp => failIllegalConstruct(s"\"${expr.operator}\" operator")
        case Asts.Select(lhs, field) =>
          for {
            ownerFormula <- generateFormula(lhs, currScope)
          } yield Select(ownerFormula, FieldResolutionTarget(field))
        case wrappingTarget: (Asts.ClosureDef | Asts.IfExpr) if allowWrappedInstr =>
          val resVal = currScope.newIntermediate("wrapped")
          val scopeToWrap = Scope.nestedInside(currScope, wrappingTarget)
          generateIRExpr(resVal, wrappingTarget, scopeToWrap)(using summon[IfGenerationMode], ReturnCollector.doNothingCollector, currItVal, currImplicitFields, IRGenTryContext.empty)
          Some(WrappedScope(resVal, scopeToWrap))
        case Asts.Sequence(stats, result) =>
          // TODO maybe try to collapse assignments when possible?
          failIllegalConstruct("instructions sequence")
        case Asts.MissingElse() => failIllegalConstruct(s"missing ${Keyword.Else}")
        case Asts.ClosureDef(params, body) => failIllegalConstruct("closure definition")
        case Asts.IfExpr(cond, thenBr, elseBr) => failIllegalConstruct(s"${Keyword.If} expression")
        case Asts.TryWith(capabilityId, body, effectType, typeArgs, args, handler) => failIllegalConstruct(s"${Keyword.Try} expression")
        case Asts.ResumeExpr(optVal) => failIllegalConstruct(s"${Keyword.Resume} expression")
        case Asts.Cast(expr, tpe) => failIllegalConstruct("dynamic cast or conversion")
        case Asts.HybridCast(expr) => failIllegalConstruct("dynamic weak cast")
        case Asts.TypeTest(expr, Asts.NamedTypeTree(typeNameRaw, Nil, Nil)) =>
          val typeName = importsCtx.applyImports(typeNameRaw)
          for {
            subj <- generateFormula(expr, currScope)
          } yield TypePredicate(subj, typeName)
        case Asts.TypeTest(expr, tpe) => failIllegalConstruct(s"cast to $tpe")
        case Asts.ReturnExpr(optVal) => failIllegalConstruct("return expression")
        case Asts.PanicExpr(msg) => failIllegalConstruct("panic expression")
        case Asts.DoExpr(capability, args) => failIllegalConstruct("do expression")
      }
    }

    generateFormula(expr, currScope)
  }

  private def mustNotBeUnit(tpe: Type, posOpt: Option[Position]): Unit = {
    if (tpe == UnitType) {
      reportError(s"$UnitType is not allowed in this position", posOpt)
    }
  }

  private def findImplicitReceiverInImports(rawFunId: FunOrVarId, currScope: Scope, posOpt: Option[Position])(using importsCtx: ImportsContext): Option[(IdValue, FunOrVarId)] = {
    currScope.getLocalValuesContextOpt.flatMap { localValsCtx =>
      importsCtx.importedFuncFor(rawFunId).map { (objId, funId) =>
        val objVal = localValsCtx.resolveObject(objId, posOpt)
        objVal -> funId
      } orElse {
        localValsCtx.getThisValue.map(_ -> rawFunId)
      }
    }
  }

  private def mkType(typeTree: Asts.TypeTree, scope: Scope)(using currImplicitFields: collection.Map[FunOrVarId, ConstructorParam], typeParamsCtx: TypeParamsContext, funInfo: FunctionInfo, importsCtx: ImportsContext, globalValsCtx: GlobalValuesContext): Type = typeTree match {
    case Asts.PrimitiveTypeTree(primitiveType) => primitiveType
    case namedTypeTree: Asts.NamedTypeTree => mkNamedType(namedTypeTree, scope)
    case Asts.ClosureTypeTree(paramTypes, resultType, enforcedPure) =>
      ClosureType(paramTypes.map(mkType(_, scope)), mkType(resultType, scope), enforcedPure)
    case Asts.CapabilityTypeTree(effectIdRaw, typeArgs) =>
      CapabilityType(NamedType(importsCtx.applyImports(effectIdRaw), typeArgs.map(mkType(_, scope)), List.empty))
    case Asts.RefinedTypeTree(baseTypeTree, predicateTree) =>
      val baseType = mkType(baseTypeTree, scope)
      generateFormula(predicateTree, scope, "type predicate")(using None) match {
        case Some(predicate) => RefinedType(baseType, predicate)
        case None => baseType
      }
    case rangeTypeTree@Asts.IntRangeTypeTree(lowerBoundOpt, upperBoundOpt, upperIncluded) =>
      import FormulasDsl.*
      IntRangeType(
        lowerBoundOpt.flatMap(lb => generateFormula(lb, scope, "range bound")(using None)),
        upperBoundOpt.flatMap(ub => generateFormula(ub, scope, "range bound")(using None)).map { ub =>
          if upperIncluded then ub else ub - 1
        }
      )
    case setTypeTree@Asts.SetTypeTree(elemTrees) =>
      val elems = elemTrees.map(generateFormula(_, scope, "set type element")(using None))
      elems.asIterableOfType[Some[ConstFormula]] match {
        case Some(elems) => RefinedType.ofSet(elems.map(_.value))
        case None => elems.filterIsInstance[Some[ConstFormula]].headOption match {
          case Some(Some(const)) => Types.baseTypeOfLiteral(const)
          case _ => NothingType // error already reported on the specific element
        }
      }
    case negativeSetTypeTree@Asts.NegativeSetTypeTree(baseTypeTree, excludedElemTrees) =>
      val baseType = mkType(baseTypeTree, scope)
      val excludedElems = excludedElemTrees.map(generateFormula(_, scope, "differential set type element")(using None))
      excludedElems.flattenIfAllDefined match {
        case Some(excludedElems) => RefinedType.ofNegativeSet(baseType, excludedElems)
        case None => NothingType // error already reported on the specific element
      }
    case Asts.NullableTypeTree(wrappedType) =>
      NullableType(mkType(wrappedType, scope))
    case Asts.UnionTypeTree(types) =>
      UnionType(SeqSet(types.map(mkType(_, scope))))
    case Asts.IntersectionTypeTree(types) =>
      IntersectionType(SeqSet(types.map(mkType(_, scope))))
    case Asts.TernaryTypeTree(cond, leftType, rightType) =>
      val left = mkType(leftType, scope)
      val right = mkType(rightType, scope)
      generateFormula(cond, scope, "condition of ternary type")(using None) match {
        case Some(cond) => TernaryType(cond, left, right)
        case None => UnionType(left, right)
      }
  }

  private def mkNamedType(namedTypeTree: Asts.NamedTypeTree, scope: Scope)(using currImplicitFields: collection.Map[FunOrVarId, ConstructorParam], typeParamsCtx: TypeParamsContext, funInfo: FunctionInfo, importsCtx: ImportsContext, globalValsCtx: GlobalValuesContext): NamedType = namedTypeTree match {
    case Asts.NamedTypeTree(rawTId@TypeIdentifier(Nil, typeName, false), typeParams, params) =>
      typeParamsCtx.resolve(rawTId) match {
        case Some(tpe) => NamedType(rawTId, List.empty, List.empty)
        case None =>
          val tid = importsCtx.importedTypeFor(typeName).getOrElse(rawTId)
          NamedType(tid, typeParams.map(mkType(_, scope)), params.flatMap(generateFormula(_, scope, s"argument of $tid")(using None)))
      }
    case Asts.NamedTypeTree(name, typeParams, params) =>
      NamedType(name, typeParams.map(mkType(_, scope)), params.flatMap(generateFormula(_, scope, s"argument of $name")(using None)))
  }

  private def sendCapturedVariablesToHeap(capturedVars: Iterable[FunOrVarId], currScope: Scope, tree: Asts.Ast): Unit = {
    for (varId <- capturedVars if !currScope.getLocalValuesContextUnsafe.valueOf(varId).toOption.exists(_.isInstanceOf[HeapVarIdValue])) {
      val heapAddr = currScope.newHeapVar(varId, tree.getPosition)
      currScope.saveInstr(MkHeapVar(heapAddr), tree)
      currScope.getLocalValuesContextUnsafe.valueOf(varId) match {
        case KnownAndInitialized(initVal, defScope, reassigStatus, typeAnnotOpt) =>
          currScope.saveInstr(HeapVarWrite(heapAddr, initVal), tree)
          heapAddr.offerAnnotType(typeAnnotOpt)
        case _ => ()
      }
      currScope.getLocalValuesContextUnsafe.remap(varId, heapAddr)
    }
  }

  private def extendWithAnyObj(supertypes: List[NamedType]): List[NamedType] =
    if supertypes.contains(anyObjType) then supertypes else (supertypes :+ anyObjType)

  private def externalVarsAssignedIn(ast: Asts.Ast): List[FunOrVarId] = {
    val assigned = mutable.LinkedHashSet.empty[FunOrVarId]
    val defined = mutable.LinkedHashSet.empty[FunOrVarId]
    ast.preorderWalk {
      case localDef: Asts.LocalDef =>
        defined.addOne(localDef.localName)
      case assignment: Asts.Assignment => assignment.lhs match {
        case Asts.VariableRef(varId) =>
          assigned.addOne(varId)
        case _ => ()
      }
      case _ => ()
    }
    val assignedVars = assigned.diff(defined)
    assignedVars.toList
  }

  private def checkCallForbiddenMethods(funId: FunOrVarId, callTree: Asts.Call): Unit = {
    if (funId == StdLib.autoIteratorFunId && !callTree.traverseDesugaringSources.exists(_.isInstanceOf[Asts.ForeachLoop])) {
      er.reportError(s"method identifier ${StdLib.autoIteratorFunId} is reserved for the automatic desugaring of for loops, methods with this identifier cannot be invoked directly", callTree.getPosition)
    }
  }

  extension (scope: Scope) private def saveInstr(instr: IRcorne.Instr, node: Asts.Ast): Unit = {
    instr match {
      case _: Scope => ()
      case _ =>
        instr.setAstNode(node)
    }
    scope.instructions.addOne(instr)
  }

  private def mkIrcorneStats(program: Program): Unit = {
    statsCollectorOpt.foreach { statsCollector =>
      for {
        func <- program.functions.values
        body <- func.bodyOpt
      } {
        statsCollector.scanIrcorne(body)
      }
      for {
        (_, init) <- program.fieldInitializers
        (_, (instructions, _)) <- init
        instr <- instructions
      } {
        statsCollector.scanIrcorne(instr)
      }
    }
  }

  private def reportError(msg: String, posOpt: Option[Position]): Unit = {
    er.report(Err(IRcorneGeneration, msg, posOpt))
  }

  private def warn(msg: String, posOpt: Option[Position]): Unit = {
    er.report(Warning(IRcorneGeneration, msg, posOpt))
  }

  private case class FunctionInfo(packagePrefix: List[String], funIdOpt: Option[FunOrVarId])

  private type CurrentItVal = Option[IdValue]

  private enum IfGenerationMode {
    case RequireElseBranch, AcceptMissingElse
  }

}
