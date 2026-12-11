package compiler.valproxies

import compiler.identifiers.{FunOrVarId, TypeIdentifier}
import compiler.irs.ircorne.Formulas.*
import compiler.irs.ircorne.IRcorne.Scope
import compiler.irs.ircorne.{FieldResolutionTarget, Formulas, InvocationTarget}
import compiler.lang.{ClassSignature, FunctionDescriptor}
import compiler.typing.Typer
import compiler.typing.contexts.{DealiasingContext, ResolutionContext, SubtypingContext, TypeParamsContext}
import compiler.util.{SeqSet, asIterableOfType, filterIsInstance}
import compiler.valproxies.ProxyStore.TermsOmissionMode
import compiler.valproxies.ProxyStore.TermsOmissionMode.{AllowConjunctsOmission, AllowDisjunctsOmission, Strict}

import scala.collection.mutable


final class ProxyStore {
  private val proxies = mutable.Map.empty[IdValue, Formula]
  private val loopProxies = mutable.Map.empty[IdValue, (beforeLoopVal: IdValue, endOfBodyVal: IdValue)]
  private val fieldAccessorProxies = mutable.Map.empty[TypeIdentifier, mutable.Set[FunOrVarId]]
  private val closureProxies = mutable.Map.empty[IdValue, PureClosureValue]
  private val knownTypes = mutable.Map.empty[IdValue, TypeIdentifier]

  def hasProxyFor(idVal: IdValue): Boolean = proxies.contains(idVal)

  def saveProxy(idVal: IdValue, proxyOpt: Option[Formula]): Unit = proxyOpt.foreach { proxy =>
    saveProxy(idVal, proxy)
  }

  def saveProxy(idVal: IdValue, proxy: Formula): Unit = {
    if (proxies.contains(idVal)) {
      throw IllegalStateException(s"proxy already set for value $idVal")
    }
    proxies(idVal) = proxy
  }

  def saveLoopProxy(inCondVal: IdValue, beforeLoopVal: IdValue, endOfBodyVal: IdValue): Unit = {
    loopProxies(inCondVal) = (beforeLoopVal, endOfBodyVal)
  }

  def saveKnownType(idVal: IdValue, tid: TypeIdentifier): Unit = {
    knownTypes(idVal) = tid
  }

  def saveAccessorProxy(classId: TypeIdentifier, fldId: FunOrVarId): Unit = {
    fieldAccessorProxies.getOrElseUpdate(classId, mutable.Set.empty).addOne(fldId)
  }

  def saveClosureProxy(idVal: IdValue, closure: PureClosureValue): Unit = {
    closureProxies.put(idVal, closure)
  }

  def validateClosurePurity(idVal: IdValue): Unit = {
    closureProxies.get(idVal).foreach { closure =>
      proxies.put(idVal, closure)
    }
  }
  
  def getIdValProxiesChain(root: IdValue): List[IdValue] = {
    val chainB = List.newBuilder[IdValue]
    var curr = root
    while (true) {
      chainB.addOne(curr)
      proxies.get(curr) match {
        case Some(next: IdValue) =>
          curr = next
        case _ =>
          return chainB.result()
      }
    }
    List.empty
  }

  def getIdValProxiesExpandingPhis(root: IdValue): Set[IdValue] = {
    val resB = Set.newBuilder[IdValue]

    def expandFrom(curr: IdValue): Unit = {
      resB.addOne(curr)
      proxies.get(curr) match {
        case Some(idVal: IdValue) => expandFrom(idVal)
        case Some(Phi(terms)) =>
          for (term <- terms.filterIsInstance[IdValue]) {
            expandFrom(term)
          }
        case _ => ()
      }
    }

    expandFrom(root)
    resB.result()
  }
  
  def getClosureProxy(idVal: IdValue): Option[PureClosureValue] = closureProxies.get(idVal)

  def accessorProxyFor(fld: FieldResolutionTarget)(using resolCtx: ResolutionContext): Option[InvocationTarget] = Option.when(fld.isResolvedAndPure) {
    fld.getReceiverSigOpt match {
      case Some(classSig: ClassSignature) =>
        for {
          fieldsSet <- fieldAccessorProxies.get(classSig.id)
          if fieldsSet.contains(fld.fieldId)
        } yield {
          val accessorSig = resolCtx.forceGetFunction(classSig.id, FunctionDescriptor(fld.fieldId, 0))
          val invkTarget = InvocationTarget(fld.fieldId)
          invkTarget.resolve(classSig, accessorSig, fld.getInstantiatedTypeUnsafe)
          invkTarget
        }
      case _ => None
    }
  }.flatten

  def developDeep(formula: Formula, bypassPurityChecks: Boolean = false, acceptPhis: Boolean = false, termsOmissionMode: TermsOmissionMode = Strict)(using ResolutionContext): Formula =
    developDeepOpt(formula, bypassPurityChecks, acceptPhis, termsOmissionMode).getOrElse(formula)

  def developDeepOpt(formula: Formula, bypassPurityChecks: Boolean = false, acceptPhis: Boolean = false, termsOmissionMode: TermsOmissionMode = Strict)(using ResolutionContext): Option[Formula] =
    dev(formula, developLocals = true, bypassPurityChecks, acceptPhis, termsOmissionMode)(using expandSelectIfAccessor)

  def developNearest(formula: Formula, bypassPurityChecks: Boolean = false, acceptPhis: Boolean = false, termsOmissionMode: TermsOmissionMode = Strict)(using ResolutionContext): Formula =
    developNearestOpt(formula, bypassPurityChecks, acceptPhis, termsOmissionMode).getOrElse(formula)

  def developNearestOpt(formula: Formula, bypassPurityChecks: Boolean = false, acceptPhis: Boolean = false, termsOmissionMode: TermsOmissionMode = Strict)(using ResolutionContext): Option[Formula] =
    dev(formula, developLocals = false, bypassPurityChecks, acceptPhis, termsOmissionMode)(using expandSelectIfAccessor)

  def developDeepIgnoreAccessorsOpt(formula: Formula, bypassPurityChecks: Boolean = false, acceptPhis: Boolean = false, termsOmissionMode: TermsOmissionMode = Strict): Option[Formula] =
    dev(formula, developLocals = true, bypassPurityChecks, acceptPhis, termsOmissionMode)(using Select(_, _))

  def developNearestIgnoreAccessorsOpt(formula: Formula, bypassPurityChecks: Boolean = false, acceptPhis: Boolean = false, termsOmissionMode: TermsOmissionMode = Strict): Option[Formula] =
    dev(formula, developLocals = false, bypassPurityChecks, acceptPhis, termsOmissionMode)(using Select(_, _))

  // TODO memoize
  private def dev(formula: Formula, developLocals: Boolean, bypassPurityChecks: Boolean, acceptPhis: Boolean, termsOmissionMode: TermsOmissionMode)
                 (using handleSelect: (rec: Formula, fld: FieldResolutionTarget) => Formula): Option[Formula] = {
    val stepRes: Option[Formula] = formula match {
      case idValue: (ParamIdValue | UninterpretedConstIdValue) => Some(idValue)
      case idValue: (ValIdValue | VarIdValue) if !developLocals => Some(idValue)
      case idValue: IdValue if proxies.contains(idValue) => Some(proxies.apply(idValue))
      case idValue: IdValue => None
      case cst: ConstFormula => Some(cst)
      case Select(owner, field) if bypassPurityChecks || field.isResolvedAndPure => for {
        owp <- dev(owner, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
      } yield handleSelect(owp, field)
      case FunCall(receiver, func, typeArgs, args) if bypassPurityChecks || func.isProvablyPure =>
        for {
          rcp <- dev(receiver, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
          argsp <- devAll(args, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
        } yield FunCall(rcp, func, typeArgs, argsp)
      case ClosureCall(callee, closureTypingTarget, args) if bypassPurityChecks || closureTypingTarget.isProvablyPure =>
        for {
          clp <- dev(callee, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
          argsp <- devAll(args, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
        } yield ClosureCall(clp, closureTypingTarget, argsp)
      case pureClosureValue: PureClosureValue => Some(pureClosureValue)
      case Plus(lhs, rhs) => for {
        lp <- dev(lhs, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
        rp <- dev(rhs, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
      } yield Plus(lp, rp)
      case Neg(operand) => for {
        op <- dev(operand, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
      } yield Neg(op)
      case Times(lhs, rhs) => for {
        lp <- dev(lhs, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
        rp <- dev(rhs, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
      } yield Times(lp, rp)
      case DivBy(lhs, rhs) => for {
        lp <- dev(lhs, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
        rp <- dev(rhs, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
      } yield DivBy(lp, rp)
      case Modulo(lhs, rhs) => for {
        lp <- dev(lhs, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
        rp <- dev(rhs, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
      } yield Modulo(lp, rp)
      case LogicalAnd(lhs, rhs) =>
        (dev(lhs, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode), dev(rhs, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)) match {
          case (Some(lp), Some(rp)) => Some(LogicalAnd(lp, rp))
          case (l, None) if termsOmissionMode == AllowConjunctsOmission => l
          case (None, r) if termsOmissionMode == AllowConjunctsOmission => r
          case _ => None
        }
      case LogicalNot(operand) => for {
        op <- dev(operand, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
      } yield LogicalNot(op)
      case LogicalOr(lhs, rhs) =>
        (dev(lhs, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode), dev(rhs, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)) match {
          case (Some(lp), Some(rp)) => Some(LogicalOr(lp, rp))
          case (l, None) if termsOmissionMode == AllowDisjunctsOmission => l
          case (None, r) if termsOmissionMode == AllowDisjunctsOmission => r
          case _ => None
        }
      case Equality(lhs, rhs) => for {
        lp <- dev(lhs, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
        rp <- dev(rhs, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
      } yield Equality(lp, rp)
      case RefEquality(lhs, rhs) => for {
        lp <- dev(lhs, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
        rp <- dev(rhs, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
      } yield RefEquality(lp, rp)
      case LessOrEq(lhs, rhs) => for {
        lp <- dev(lhs, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
        rp <- dev(rhs, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
      } yield LessOrEq(lp, rp)
      case LessThan(lhs, rhs) => for {
        lp <- dev(lhs, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
        rp <- dev(rhs, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
      } yield LessThan(lp, rp)
      case TypePredicate(subject, tpe) => for {
        sp <- dev(subject, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
      } yield TypePredicate(sp, tpe)
      case Phi(terms) if terms.size == 1 => dev(terms.head, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
      case Phi(terms) if acceptPhis =>
        val flattenedTermsOpt = terms.foldRight(Option(List.empty[Formula])) { (curr, accOpt) =>
          for {
            acc <- accOpt
            d <- dev(curr, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
          } yield d.flattenPhis ++ acc
        }
        flattenedTermsOpt.map(Phi(_))
      case _ => None
    }
    (stepRes match {
      case Some(res) if res == formula => Some(res)
      case Some(res) => dev(res, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode)
      case None => None
    }).orElse {
      Option.when(formula.isInstanceOf[ValIdValue | VarIdValue]) {
        formula
      }
    }
  }

  def findInitializationTypesOf(origin: IdValue): Option[Iterable[TypeIdentifier]] = {
    val typeIds = mutable.HashSet.empty[TypeIdentifier]
    val front = mutable.Queue.empty[IdValue]
    val alreadyExplored = mutable.Set.empty[IdValue]

    def enqueue(idVal: IdValue): Unit = {
      if (alreadyExplored.add(idVal)) {
        front.enqueue(idVal)
      }
    }

    enqueue(origin)
    while (front.nonEmpty) {
      val curr = front.dequeue()
      knownTypes.get(curr) match {
        case Some(tid) =>
          typeIds.add(tid)
        case None =>
          loopProxies.get(curr) match {
            case Some((beforeLoopVal, endOfBodyVal)) =>
              enqueue(beforeLoopVal)
              enqueue(endOfBodyVal)
            case None =>
              proxies.get(curr) match {
                case Some(next: IdValue) if next != curr =>
                  enqueue(next)
                case Some(Phi(terms)) => terms.asIterableOfType[IdValue] match {
                  case Some(terms) =>
                    for (term <- terms) {
                      enqueue(term)
                    }
                  case None =>
                    return None
                }
                case _ =>
                  return None
              }
          }
      }
    }
    Some(typeIds.toList)
  }

  private def expandSelectIfAccessor(owp: Formula, field: FieldResolutionTarget)(using ResolutionContext): Formula = accessorProxyFor(field) match {
    case Some(invkTarget) => FunCall(owp, invkTarget, List.empty, List.empty)
    case None => Select(owp, field)
  }

  private def devAll(ls: List[Formula], developLocals: Boolean, bypassPurityChecks: Boolean, acceptPhis: Boolean, termsOmissionMode: TermsOmissionMode)(using (rec: Formula, fld: FieldResolutionTarget) => Formula): Option[List[Formula]] = {
    ls.foldRight(Option(List.empty[Formula])) {
      case (curr, Some(acc)) => dev(curr, developLocals, bypassPurityChecks, acceptPhis, termsOmissionMode).map(_ :: acc)
      case _ => None
    }
  }

  def extractRawBranchingInfos(cond: IdValue, ambientBranchingInfo: BranchingInfo, outerScope: Scope)
                              (using tpCtx: TypeParamsContext, typer: Typer, dealiasingCtx: DealiasingContext, resolCtx: ResolutionContext, subtypingCtx: SubtypingContext): (BranchingInfo, BranchingInfo) = {
    val infoIfTrueNearest = developNearestOpt(cond, termsOmissionMode = AllowConjunctsOmission).map(infosFor(_)(using outerScope)).map(_._1).getOrElse(BranchingInfo.empty)
    val infoIfTrueDeep = developDeepOpt(cond, termsOmissionMode = AllowConjunctsOmission).map(infosFor(_)(using outerScope)).map(_._1).getOrElse(BranchingInfo.empty)
    val infoIfFalseNearest = developNearestOpt(cond, termsOmissionMode = AllowDisjunctsOmission).map(infosFor(_)(using outerScope)).map(_._2).getOrElse(BranchingInfo.empty)
    val infoIfFalseDeep = developDeepOpt(cond, termsOmissionMode = AllowDisjunctsOmission).map(infosFor(_)(using outerScope)).map(_._2).getOrElse(BranchingInfo.empty)
    (ambientBranchingInfo ++ infoIfTrueNearest ++ infoIfTrueDeep,
      ambientBranchingInfo ++ infoIfFalseNearest ++ infoIfFalseDeep)
  }

  def rawInfosFor(cond: Formula, outerScope: Scope)(using dealiasingCtx: DealiasingContext): (BranchingInfo, BranchingInfo) =
    infosFor(cond)(using outerScope)

  private def infosFor(cond: Formula)(using outerScope: Scope, dealiasingCtx: DealiasingContext): (BranchingInfo, BranchingInfo) = {
    cond match {
      case LogicalAnd(lhs, rhs) =>
        val (leftTrueInfos, leftFalseInfos) = infosFor(lhs)
        val (rightTrueInfos, rightFalseInfos) = infosFor(rhs)
        (leftTrueInfos ++ rightTrueInfos, BranchingInfo.ofAssumptions(computeOr(leftFalseInfos.assumptions, rightFalseInfos.assumptions)))
      case LogicalOr(lhs, rhs) =>
        val (leftTrueInfos, leftFalseInfos) = infosFor(lhs)
        val (rightTrueInfos, rightFalseInfos) = infosFor(rhs)
        (BranchingInfo.ofAssumptions(computeOr(leftTrueInfos.assumptions, rightTrueInfos.assumptions)), leftFalseInfos ++ rightFalseInfos)
      case LogicalNot(operand) =>
        val (operandTrueInfos, operandFalseInfos) = infosFor(operand)
        (operandFalseInfos, operandTrueInfos)
      // TODO maybe add a reference equality operator? or force overrides of equal to only work on two objects of exact same type
      case eq@Equality(lhs, rhs) =>
        (BranchingInfo.ofAssumption(eq), BranchingInfo.ofAssumption(LogicalNot(eq)))
      case leq@LessOrEq(lhs, rhs) =>
        (BranchingInfo.ofAssumption(leq), BranchingInfo.ofAssumption(LessThan(rhs, lhs)))
      case lt@LessThan(lhs, rhs) =>
        (BranchingInfo.ofAssumption(lt), BranchingInfo.ofAssumption(LessOrEq(rhs, lhs)))
      case TypePredicate(subject, tpe) =>
        (BranchingInfo.ofPositiveSmartcast(subject, tpe), BranchingInfo.ofNegativeSmartcast(subject, tpe))
      case cond => (BranchingInfo.ofAssumption(cond), BranchingInfo.ofAssumption(LogicalNot(cond)))
    }
  }
  
  private def computeOr(left: SeqSet[Formula], right: SeqSet[Formula]): SeqSet[Formula] = {
    val leftSubjToCand = Map.from(for {
      f <- left
      subjCand <- getSubjectCandidates(f)
    } yield subjCand -> f)
    val rightSubjToCand = Map.from(for {
      f <- right
      subjCand <- getSubjectCandidates(f)
    } yield subjCand -> f)
    SeqSet(for {
      subj <- leftSubjToCand.keySet.intersect(rightSubjToCand.keySet)
    } yield LogicalOr(leftSubjToCand.apply(subj), rightSubjToCand.apply(subj)))
  }
  
  private def getSubjectCandidates(formula: Formula): List[IdValue] = formula match {
    case value: IdValue => List(value)
    case Equality(lhs, rhs) => getSubjectCandidates(lhs) ++ getSubjectCandidates(rhs)
    case RefEquality(lhs, rhs) => getSubjectCandidates(lhs) ++ getSubjectCandidates(rhs)
    case LessOrEq(lhs, rhs) => getSubjectCandidates(lhs) ++ getSubjectCandidates(rhs)
    case LessThan(lhs, rhs) => getSubjectCandidates(lhs) ++ getSubjectCandidates(rhs)
    case _ => List.empty
  }

  override def toString: String = "ProxyStore {\n" ++ proxies.mkString("\n").indent(2) ++ "}"

}

object ProxyStore {

  enum TermsOmissionMode {
    case AllowConjunctsOmission, AllowDisjunctsOmission, Strict
  }

}
