module
public import WordHashCommonBackendTransferPhysicalCharge
public import WordHashCommonBackendOwnedBatch

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendBatchPhysicalCharge
open WordHashLookupPacket (Word word word_value)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedCallerContext (SameContext)
open WordHashCommonBackendOwnedBatch (nextPhysical)

attribute [local irreducible] WordHashPhysicalControl.transfer

def profile {width : Nat} (base : Word width) (remaining : Nat) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :=
  WordHashPhysicalControlCost.batchProfile base.val input.limit input.frame (word width remaining) input.packet physical

def factor : Nat := WordHashCommonBackendTransferPhysicalCharge.factor+1

theorem profile_context (width : Nat) (base : Word width) (remaining : Nat)
    (before after : Input width) (physical : WordHashPhysicalControl.State width) (same : SameContext before after) :
    profile base remaining after physical=profile base remaining before physical := by
  unfold profile
  rw [same.1,same.2.1,same.2.2]

theorem profile_zero {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (fits : 0<2^width) :
    (profile base 0 input physical).2=8 := by
  unfold profile
  rw [WordHashPhysicalControlCost.batchProfile]
  simp only [word_value width 0 fits] <;> rfl

theorem profile_succ {width : Nat} (base : Word width) (remaining : Nat) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (fits : remaining+1<2^width) :
    (profile base (remaining+1) input physical).2=
      if physical.oldCount.val=0 then 16 else
        (WordHashCommonBackendTransferPhysicalCharge.profile base input physical).2+
          (profile base remaining input (nextPhysical base input physical)).2+64 := by
  unfold profile
  rw [WordHashPhysicalControlCost.batchProfile]
  have nonzero : remaining+1≠0 := Nat.succ_ne_zero remaining
  simp only [word_value width (remaining+1) fits,nonzero,dite_false,Nat.add_sub_cancel,
    WordHashPhysicalControlCost.transfer_erasure]
  split <;> simp_all <;> rfl

theorem charge {width : Nat} (base : Word width) :
    ∀ (remaining : Nat) (input : Input width) (physical : WordHashPhysicalControl.State width),
      remaining<2^width → WordHashCommonBackendOwnedBatch.charge base remaining input physical+1≤
        factor*(profile base remaining input physical).2 := by
  intro remaining
  induction remaining with
  | zero =>
    intro input physical fits
    have positive : 1≤factor := by unfold factor;omega
    have scaled:=Nat.mul_le_mul_right 8 positive
    rw [profile_zero base input physical fits]
    change 0+1≤factor*8
    omega
  | succ remaining ih =>
    intro input physical fits
    have positive : 1≤factor := by unfold factor;omega
    by_cases empty : physical.oldCount.val=0
    · rw [profile_succ base remaining input physical fits]
      simp only [WordHashCommonBackendOwnedBatch.charge,empty,ite_true]
      have scaled:=Nat.mul_le_mul_right 16 positive
      omega
    · have transfer:=WordHashCommonBackendTransferPhysicalCharge.charge base input physical
      have included : WordHashCommonBackendTransferPhysicalCharge.factor≤factor := by unfold factor;omega
      have first:=Nat.le_trans transfer (Nat.mul_le_mul_right _ included)
      have tail:=ih (WordHashCommonBackendOwnedTransfer.outputInput base input physical)
        (nextPhysical base input physical) (by omega)
      have same:=WordHashCommonBackendOwnedCallerContext.transfer_output_context width base input physical
      rw [profile_context width base remaining input (WordHashCommonBackendOwnedTransfer.outputInput base input physical)
        (nextPhysical base input physical) same] at tail
      rw [profile_succ base remaining input physical fits]
      simp only [WordHashCommonBackendOwnedBatch.charge,empty,ite_false]
      rw [Nat.mul_add,Nat.mul_add]
      have fixed:=Nat.mul_le_mul_right 64 positive
      omega

theorem native_run_charge (width : Nat) (base : Word width) (hword : 7<2^width)
    (remaining : Nat) (fits : remaining<2^width) (state : State width) (ready : Ready width state)
    (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    (WordHashCommonBackendOwnedBatch.run width base hword remaining state ready).2≤
      factor*(profile base remaining input physical).2 := by
  have actual:=WordHashCommonBackendOwnedBatch.run_correct_cost width base hword remaining state ready input physical h cache owned
  have runBound:=actual.2.2.2
  have bounded:=charge base remaining input physical fits
  omega

theorem native_profile_charge (width : Nat) (base : Word width) (hword : 7<2^width)
    (remaining : Nat) (fits : remaining<2^width) (state : State width) (ready : Ready width state)
    (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    (WordHashCommonBackendOwnedBatch.profile width base hword remaining state ready).2≤
      factor*(profile base remaining input physical).2 := by
  have actual:=WordHashCommonBackendOwnedBatch.profile_correct_cost width base hword remaining fits state ready input physical h cache owned
  exact Nat.le_trans actual.2.2.2.2 (charge base remaining input physical fits)
end DynamicLexBFS.WordHashCommonBackendBatchPhysicalCharge
