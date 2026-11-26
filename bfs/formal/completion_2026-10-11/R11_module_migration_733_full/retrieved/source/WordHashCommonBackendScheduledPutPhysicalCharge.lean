module
public import WordHashCommonBackendBatchPhysicalCharge
public import WordHashCommonBackendOwnedScheduledPut
public import WordHashPhysicalScheduleCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendScheduledPutPhysicalCharge
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedScheduledPut (edited)
attribute [local irreducible] WordHashPhysicalControl.dual WordHashPhysicalControlCost.dualProfile

def profile {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :=
  WordHashPhysicalScheduleCost.putProfile base.val input.limit input.frame input.packet input.value input.next physical

def factor : Nat := WordHashCommonBackendDualPhysicalCharge.factor+WordHashCommonBackendBatchPhysicalCharge.factor+2

theorem batch_profile {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendBatchPhysicalCharge.profile base 4 (WordHashCommonBackendOwnedDual.outputInput base input physical)
        (edited base input physical).state=
      WordHashPhysicalControlCost.batchProfile base.val input.limit input.frame (WordHashLookupPacket.word width 4)
        input.packet (WordHashCommonBackendDualPhysicalCharge.profile base input physical).1.state := by
  have same:=WordHashCommonBackendOwnedCallerContext.dual_output_context width base input physical
  rw [WordHashCommonBackendBatchPhysicalCharge.profile_context width base 4 input
    (WordHashCommonBackendOwnedDual.outputInput base input physical) (edited base input physical).state same]
  simp only [WordHashCommonBackendBatchPhysicalCharge.profile,WordHashCommonBackendDualPhysicalCharge.profile,
    WordHashPhysicalControlCost.dual_erasure]
  rfl

theorem profile_equation {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    (profile base input physical).2=
      if (edited base input physical).accepted then
        (WordHashCommonBackendDualPhysicalCharge.profile base input physical).2+
          (WordHashCommonBackendBatchPhysicalCharge.profile base 4 (WordHashCommonBackendOwnedDual.outputInput base input physical)
            (edited base input physical).state).2+48
      else (WordHashCommonBackendDualPhysicalCharge.profile base input physical).2+32 := by
  rw [batch_profile]
  dsimp only [profile,WordHashPhysicalScheduleCost.putProfile,WordHashCommonBackendDualPhysicalCharge.profile,edited]
  simp only [WordHashPhysicalControlCost.dual_erasure]
  split <;> simp_all <;> rfl

theorem profile_positive {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) : 1≤(profile base input physical).2 := by
  rw [profile_equation]
  split <;> omega

theorem charge {width : Nat} (base : Word width) (hword : 7<2^width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendOwnedScheduledPut.charge base input physical≤factor*(profile base input physical).2 := by
  have first:=WordHashCommonBackendDualPhysicalCharge.charge base input physical
  have included : (WordHashCommonBackendDualPhysicalCharge.profile base input physical).2≤(profile base input physical).2 := by
    rw [profile_equation]
    split <;> omega
  have scaled:=Nat.le_trans first (Nat.mul_le_mul_left WordHashCommonBackendDualPhysicalCharge.factor included)
  have fixedPart : 2≤2*(profile base input physical).2 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 2 (profile_positive base input physical)
  cases flag : (edited base input physical).accepted with
  | false =>
    simp only [WordHashCommonBackendOwnedScheduledPut.charge,WordHashCommonBackendOwnedScheduledPut.finishCharge,flag]
    unfold factor
    rw [Nat.add_mul,Nat.add_mul]
    omega
  | true =>
    have batch:=WordHashCommonBackendBatchPhysicalCharge.charge base 4
      (WordHashCommonBackendOwnedDual.outputInput base input physical) (edited base input physical).state (by omega)
    have bincluded : (WordHashCommonBackendBatchPhysicalCharge.profile base 4
        (WordHashCommonBackendOwnedDual.outputInput base input physical) (edited base input physical).state).2≤
        (profile base input physical).2 := by
      rw [profile_equation]
      simp only [flag,ite_true]
      omega
    have last:=Nat.le_trans batch (Nat.mul_le_mul_left WordHashCommonBackendBatchPhysicalCharge.factor bincluded)
    simp only [WordHashCommonBackendOwnedScheduledPut.charge,WordHashCommonBackendOwnedScheduledPut.finishCharge,flag]
    unfold factor
    rw [Nat.add_mul,Nat.add_mul]
    omega

theorem native_run_charge (width : Nat) (base : Word width) (state : State width) (ready : Ready width state)
    (hword : 7<2^width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    (WordHashCommonBackendOwnedScheduledPut.run width base state ready hword).2≤factor*(profile base input physical).2 := by
  have actual:=WordHashCommonBackendOwnedScheduledPut.run_correct_cost width base state ready hword input physical h cache owned
  exact Nat.le_trans actual.2.2.2.2 (charge base hword input physical)
end DynamicLexBFS.WordHashCommonBackendScheduledPutPhysicalCharge
