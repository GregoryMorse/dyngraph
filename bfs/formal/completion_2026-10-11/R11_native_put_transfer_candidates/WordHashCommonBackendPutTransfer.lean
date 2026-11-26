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

theorem prepared_logical_charge (dataWidth : Nat) (base : Word dataWidth) (capacity start cap : Nat)
    (initialized live : Word dataWidth) (logical : StackState dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : Rep base.val capacity logical physical)
    (prepared : Live dataWidth × Nat) (hn : CoreRep dataWidth prepared.1.val.backend physical)
    (chargeBound : Nat) (hp : prepared.2≤chargeBound)
    (hw : base.val+capacity<2^dataWidth)
    (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment dataWidth start cap initialized live)
    (hb : start+7*cap≤base.val) (hf : start+7*cap<2^dataWidth) (hword : 7<2^dataWidth) :
    (WordHashCommonBackendBankPutCore.profilePrepared dataWidth base prepared hword).2≤
      chargeBound+(fixed+queryFactor*extra logical) := by
  have ht:=cases_logical_charge dataWidth base capacity start cap initialized live logical physical h prepared.1 hn hw hc hb hf hword
  exact Nat.add_le_add hp ht

theorem saved_logical_charge (dataWidth : Nat) (base : Word dataWidth) (capacity start cap : Nat)
    (initialized live : Word dataWidth) (logical : StackState dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : Rep base.val capacity logical physical)
    (saved : Live dataWidth × Nat) (hn : CoreRep dataWidth saved.1.val.backend physical)
    (chargeBound : Nat) (hp : saved.2≤chargeBound)
    (hw : base.val+capacity<2^dataWidth)
    (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment dataWidth start cap initialized live)
    (hb : start+7*cap≤base.val) (hf : start+7*cap<2^dataWidth) (hword : 7<2^dataWidth) :
    (WordHashCommonBackendBankPutCore.profilePrepared dataWidth base
      (WordHashCommonBackendBankPutCore.startFromSaved dataWidth base saved hword) hword).2≤
      chargeBound+queryFactor*(WordHashInteriorKernelCost.queryProfile logical).2+
        (fixed+queryFactor*extra (WordHashInteriorKernelCost.queryRaw logical)) := by
  have hq:=WordHashCommonBackendQueryTransfer.bank_lookup_logical_charge dataWidth base capacity start cap initialized live
    logical physical h saved.1 hn hw hc hb hf hword
  have hs:=WordHashCommonBackendBankState.lookup_refines dataWidth base saved.1 hword physical hn
  have hr:=WordHashPhysicalKernels.query_refines base.val capacity start cap initialized live logical physical h hw hc hb hf hword
  have hctx:=(WordHashPhysicalKernels.query_context logical).trans hc
  exact prepared_logical_charge dataWidth base capacity start cap initialized live _ _ hr
    (WordHashCommonBackendBankPutCore.startFromSaved dataWidth base saved hword) hs.1 _
    (Nat.add_le_add hp hq) hw hctx hb hf hword

theorem absorb_core (allowance fixedCharge factor actual first second reference : Nat)
    (ha : actual≤allowance+factor*first+(fixedCharge+factor*second))
    (ht : first+1+second≤reference) : actual≤(allowance+fixedCharge+factor)*reference := by
  have h1 : 1≤reference := by omega
  have hsum : first+second≤reference := by omega
  have hm:=Nat.mul_le_mul_left factor hsum
  have hf:=Nat.mul_le_mul_left (allowance+fixedCharge) h1
  simp only [Nat.mul_add] at hm
  rw [Nat.mul_one,Nat.add_mul] at hf
  simp only [Nat.add_mul]
  omega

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
  have hs:=WordHashCommonBackendBankState.caller_refines dataWidth .save state physical hn
  have hsave:=WordHashPhysicalCaller.raw_refines base.val capacity WordHashCallerIR.saveCode logical physical h
  have hctxs:=(WordHashInteriorKernels.save_context logical.store).trans hc
  have combined:=saved_logical_charge dataWidth base capacity start cap initialized live lsaved psaved hsave
    (WordHashCommonBackendBankState.call dataWidth (.caller .save) state) hs.1 _ hs.2 hw hctxs hb hf hword
  have ha : (WordHashCommonBackendBankPutCore.profile dataWidth base state hword).2≤
      WordHashCommonROMNativeCall.allowance+queryFactor*(WordHashInteriorKernelCost.queryProfile lsaved).2+
        (fixed+queryFactor*extra (WordHashInteriorKernelCost.queryRaw lsaved)) := combined
  have ht:=WordHashPhysicalMutationCost.put_tail_bound logical
  change (WordHashInteriorKernelCost.queryProfile lsaved).2+1+extra (WordHashInteriorKernelCost.queryRaw lsaved)≤
    (WordHashInteriorKernelCost.putStoredProfile logical).2 at ht
  exact absorb_core _ _ _ _ _ _ _ ha ht

end DynamicLexBFS.WordHashCommonBackendPutTransfer
