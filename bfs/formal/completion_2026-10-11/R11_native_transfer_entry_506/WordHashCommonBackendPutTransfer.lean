import WordHashCommonBackendQueryTransfer
import WordHashCommonBackendBankPutCore
set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendPutTransfer
open WordHashLookupPacket (Word)
open WordHashCommonBackendBankState (Live)
open WordHashCommonBackendCore (CoreRep)
open WordHashPhysicalStack (Rep)
open WordHashInteriorUnlinkCost (StackState)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance WordHashCommonBackendLookup.factor

def queryFactor : Nat := WordHashCommonROMNativeCall.allowance+30+WordHashCommonBackendLookup.factor
def fixed : Nat := 7*WordHashCommonROMNativeCall.allowance+75+
  56*(WordHashInteriorKernelCost.overwriteInputsCode.length+WordHashInteriorKernelCost.putInputsCode.length)

def extra {dataWidth : Nat} (logical : StackState dataWidth) : Nat :=
  if WordHashInteriorStore.test WordHashWordPut.missing logical.store then 0 else
    (WordHashInteriorKernelCost.overwriteProfile
      (WordHashInteriorKernelCost.callerRaw WordHashCallerIR.restoreCode logical)).2

theorem overwrite_charge (dataWidth : Nat) (base : Word dataWidth) (capacity start cap : Nat)
    (initialized live : Word dataWidth) (logical : StackState dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : Rep base.val capacity logical physical)
    (state : Live dataWidth) (hn : CoreRep dataWidth state.val.backend physical)
    (hw : base.val+capacity<2^dataWidth)
    (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment dataWidth start cap initialized live)
    (hb : start+7*cap≤base.val) (hf : start+7*cap<2^dataWidth) (hword : 7<2^dataWidth) :
    (WordHashCommonBackendBankMutation.overwrite dataWidth base state hword).2≤
      queryFactor*(WordHashInteriorKernelCost.overwriteProfile logical).2+
        56*WordHashInteriorKernelCost.overwriteInputsCode.length+WordHashCommonROMNativeCall.allowance := by
  have hq:=WordHashCommonBackendQueryTransfer.bank_lookup_logical_charge dataWidth base capacity start cap initialized live
    logical physical h state hn hw hc hb hf hword
  have hs:=WordHashCommonBackendBankState.lookup_refines dataWidth base state hword physical hn
  have hi:=WordHashCommonBackendBankMutation.list_refines dataWidth base WordHashInteriorKernelCost.overwriteInputsCode
    WordHashCommonBackendBankMutation.overwrite_supported _ _ hs.1
  have hk:=WordHashCommonBackendBankFixed.kernel_refines dataWidth base .overwrite _ _ hi.1
  have hv:=WordHashPhysicalMutationCost.overwrite_tail_bound logical
  have hle : (WordHashInteriorKernelCost.queryProfile logical).2≤(WordHashInteriorKernelCost.overwriteProfile logical).2 := by omega
  have hm:=Nat.mul_le_mul_left queryFactor hle
  have result:=Nat.add_le_add (Nat.add_le_add hq hi.2) hk.2
  change (WordHashCommonBackendBankMutation.overwrite dataWidth base state hword).2≤
    queryFactor*(WordHashInteriorKernelCost.queryProfile logical).2+
      56*WordHashInteriorKernelCost.overwriteInputsCode.length+WordHashCommonROMNativeCall.allowance at result
  exact Nat.le_trans result (Nat.add_le_add_right (Nat.add_le_add_right hm _) _)

theorem overwrite_case_charge (dataWidth : Nat) (base : Word dataWidth) (capacity start cap : Nat)
    (initialized live : Word dataWidth) (logical : StackState dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : Rep base.val capacity logical physical)
    (state : Live dataWidth) (hn : CoreRep dataWidth state.val.backend physical)
    (hw : base.val+capacity<2^dataWidth)
    (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment dataWidth start cap initialized live)
    (hb : start+7*cap≤base.val) (hf : start+7*cap<2^dataWidth) (hword : 7<2^dataWidth) :
    (WordHashCommonBackendPutCases.overwriteCase dataWidth base state hword).2≤
      WordHashCommonROMNativeCall.allowance+
        (queryFactor*(WordHashInteriorKernelCost.overwriteProfile
          (WordHashInteriorKernelCost.callerRaw WordHashCallerIR.restoreCode logical)).2+
          56*WordHashInteriorKernelCost.overwriteInputsCode.length+WordHashCommonROMNativeCall.allowance)+
        WordHashCommonROMNativeCall.allowance := by
  have hr:=WordHashCommonBackendBankState.caller_refines dataWidth .restore state physical hn
  have hl:=WordHashPhysicalCaller.raw_refines base.val capacity WordHashCallerIR.restoreCode logical physical h
  have hctx:=(WordHashInteriorKernels.restore_context logical.store).trans hc
  have ho:=overwrite_charge dataWidth base capacity start cap initialized live _ _ hl _ hr.1 hw hctx hb hf hword
  have hc':=WordHashCommonBackendBankMutation.overwrite_refines dataWidth base _ hword _ hr.1
  have hf':=WordHashCommonBackendBankFixed.kernel_refines dataWidth base (.finish true) _ _ hc'.1
  exact Nat.add_le_add (Nat.add_le_add hr.2 ho) hf'.2

theorem cases_logical_charge (dataWidth : Nat) (base : Word dataWidth) (capacity start cap : Nat)
    (initialized live : Word dataWidth) (logical : StackState dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : Rep base.val capacity logical physical)
    (state : Live dataWidth) (hn : CoreRep dataWidth state.val.backend physical)
    (hw : base.val+capacity<2^dataWidth)
    (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment dataWidth start cap initialized live)
    (hb : start+7*cap≤base.val) (hf : start+7*cap<2^dataWidth) (hword : 7<2^dataWidth) :
    (WordHashCommonBackendPutCases.profile dataWidth base state hword).2≤fixed+queryFactor*extra logical := by
  have hm:=WordHashCommonBackendBankGuard.missing_refines dataWidth state physical hn
  have he:=WordHashPhysicalLoops.test_equal base.val capacity logical physical h WordHashWordPut.missing ⟨True.intro,True.intro⟩
  by_cases missing : WordHashInteriorStore.test WordHashWordPut.missing physical.store=true
  · have hr:=WordHashCommonBackendBankGuard.room_refines dataWidth
      (WordHashCommonBackendBankGuard.missing dataWidth state).1.1 physical hm.1
    by_cases room : WordHashInteriorStore.test WordHashWordPut.room physical.store=true
    · have hi:=WordHashCommonBackendBankMutation.insert_refines dataWidth base
        (WordHashCommonBackendBankGuard.room dataWidth (WordHashCommonBackendBankGuard.missing dataWidth state).1.1).1.1 physical hr.1
      have bound:=Nat.add_le_add (Nat.add_le_add hm.2.2 hr.2.2) hi.2
      simp only [WordHashCommonBackendPutCases.profile,hm.2.1,hr.2.1,missing,room,ite_true]
      simp only [extra,←he,missing,ite_true,Nat.mul_zero,Nat.add_zero]
      unfold fixed
      omega
    · have hf':=WordHashCommonBackendBankFixed.kernel_refines dataWidth base (.finish false)
        (WordHashCommonBackendBankGuard.room dataWidth (WordHashCommonBackendBankGuard.missing dataWidth state).1.1).1.1 physical hr.1
      have bound:=Nat.add_le_add (Nat.add_le_add hm.2.2 hr.2.2) hf'.2
      simp only [WordHashCommonBackendPutCases.profile,hm.2.1,hr.2.1,missing,room,Bool.false_eq_true,ite_true,ite_false]
      simp only [extra,←he,missing,ite_true,Nat.mul_zero,Nat.add_zero]
      unfold fixed
      omega
  · have ho:=overwrite_case_charge dataWidth base capacity start cap initialized live logical physical h
      (WordHashCommonBackendBankGuard.missing dataWidth state).1.1 hm.1 hw hc hb hf hword
    have bound:=Nat.add_le_add hm.2.2 ho
    simp only [WordHashCommonBackendPutCases.profile,hm.2.1,missing,Bool.false_eq_true,ite_false]
    simp only [extra,←he,missing,Bool.false_eq_true,ite_false]
    unfold fixed
    omega

def coreFactor : Nat := WordHashCommonROMNativeCall.allowance+fixed+queryFactor

theorem core_logical_charge (dataWidth : Nat) (base : Word dataWidth) (capacity start cap : Nat)
    (initialized live : Word dataWidth) (logical : StackState dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : Rep base.val capacity logical physical)
    (state : Live dataWidth) (hn : CoreRep dataWidth state.val.backend physical)
    (hw : base.val+capacity<2^dataWidth)
    (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment dataWidth start cap initialized live)
    (hb : start+7*cap≤base.val) (hf : start+7*cap<2^dataWidth) (hword : 7<2^dataWidth) :
    (WordHashCommonBackendBankPutCore.profile dataWidth base state hword).2≤
      coreFactor*(WordHashInteriorKernelCost.putStoredProfile logical).2 := by
  let lsaved:=WordHashInteriorKernelCost.callerRaw WordHashCallerIR.saveCode logical
  let psaved:=WordHashPhysicalCaller.raw WordHashCallerIR.saveCode physical
  let saved:=WordHashCommonBackendBankState.call dataWidth (.caller .save) state
  let lsearched:=WordHashInteriorKernelCost.queryRaw lsaved
  let psearched:=WordHashPhysicalKernels.query base.val psaved
  let queried:=WordHashCommonBackendBankState.lookup dataWidth base saved.1 hword
  have hs:=WordHashCommonBackendBankState.caller_refines dataWidth .save state physical hn
  have hsave:=WordHashPhysicalCaller.raw_refines base.val capacity WordHashCallerIR.saveCode logical physical h
  have hctxs:=(WordHashInteriorKernels.save_context logical.store).trans hc
  have hq:=WordHashCommonBackendQueryTransfer.bank_lookup_logical_charge dataWidth base capacity start cap initialized live
    lsaved psaved hsave saved.1 hs.1 hw hctxs hb hf hword
  have hsearch:=WordHashPhysicalKernels.query_refines base.val capacity start cap initialized live lsaved psaved hsave hw hctxs hb hf hword
  have hctxq:=(WordHashPhysicalKernels.query_context lsaved).trans hctxs
  have hqn:=WordHashCommonBackendBankState.lookup_refines dataWidth base saved.1 hword psaved hs.1
  have hcases:=cases_logical_charge dataWidth base capacity start cap initialized live lsearched psearched hsearch
    queried.1 hqn.1 hw hctxq hb hf hword
  have combined:=Nat.add_le_add (Nat.add_le_add hs.2 hq) hcases
  have ha : (WordHashCommonBackendBankPutCore.profile dataWidth base state hword).2≤
      WordHashCommonROMNativeCall.allowance+queryFactor*(WordHashInteriorKernelCost.queryProfile lsaved).2+
        (fixed+queryFactor*extra lsearched) := combined
  have ht:=WordHashPhysicalMutationCost.put_tail_bound logical
  change (WordHashInteriorKernelCost.queryProfile lsaved).2+1+extra lsearched≤
    (WordHashInteriorKernelCost.putStoredProfile logical).2 at ht
  have h1 : 1≤(WordHashInteriorKernelCost.putStoredProfile logical).2 := by omega
  have hsum : (WordHashInteriorKernelCost.queryProfile lsaved).2+extra lsearched≤
      (WordHashInteriorKernelCost.putStoredProfile logical).2 := by omega
  have hm:=Nat.mul_le_mul_left queryFactor hsum
  have hf':=Nat.mul_le_mul_left (WordHashCommonROMNativeCall.allowance+fixed) h1
  simp only [Nat.mul_add] at hm
  rw [Nat.mul_one] at hf'
  rw [Nat.add_mul] at hf'
  simp only [coreFactor,Nat.add_mul]
  omega

end DynamicLexBFS.WordHashCommonBackendPutTransfer
