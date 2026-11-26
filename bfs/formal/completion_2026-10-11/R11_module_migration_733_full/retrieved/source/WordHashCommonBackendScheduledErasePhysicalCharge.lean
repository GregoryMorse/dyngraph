module
public import WordHashCommonBackendBatchPhysicalCharge
public import WordHashCommonBackendEraseBothPhysicalCharge
public import WordHashCommonBackendOwnedScheduledErase
public import WordHashPhysicalScheduleCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendScheduledErasePhysicalCharge
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedScheduledErase (afterInput erased)
attribute [local irreducible] WordHashPhysicalControl.eraseBoth WordHashPhysicalControlCost.eraseBothProfile

def profile {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :=
  WordHashPhysicalScheduleCost.eraseProfile base.val input.limit input.frame input.packet input.value physical

def factor : Nat := WordHashCommonBackendControlErasePhysicalCharge.factor+WordHashCommonBackendBatchPhysicalCharge.factor

theorem batch_profile {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendBatchPhysicalCharge.profile base 4 (afterInput base input physical) (erased base input physical)=
      WordHashPhysicalControlCost.batchProfile base.val input.limit input.frame (WordHashLookupPacket.word width 4)
        input.packet (WordHashCommonBackendEraseBothPhysicalCharge.profile base input physical).1.state := by
  have same:=WordHashCommonBackendOwnedScheduledErase.erased_context width base input physical
  rw [WordHashCommonBackendBatchPhysicalCharge.profile_context width base 4 input
    (afterInput base input physical) (erased base input physical) same]
  simp only [WordHashCommonBackendBatchPhysicalCharge.profile,WordHashCommonBackendEraseBothPhysicalCharge.profile,
    WordHashPhysicalControlCost.erase_both_erasure]
  rfl

theorem profile_equation {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    (profile base input physical).2=(WordHashCommonBackendEraseBothPhysicalCharge.profile base input physical).2+
      (WordHashCommonBackendBatchPhysicalCharge.profile base 4 (afterInput base input physical) (erased base input physical)).2+48 := by
  rw [batch_profile]
  rfl

theorem profile_positive {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) : 1≤(profile base input physical).2 := by
  rw [profile_equation]
  omega

theorem charge {width : Nat} (base : Word width) (hword : 7<2^width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendOwnedScheduledErase.charge base input physical≤factor*(profile base input physical).2 := by
  have first:=WordHashCommonBackendEraseBothPhysicalCharge.charge base input physical
  have batch:=WordHashCommonBackendBatchPhysicalCharge.charge base 4 (afterInput base input physical) (erased base input physical) (by omega)
  have eincluded : (WordHashCommonBackendEraseBothPhysicalCharge.profile base input physical).2≤(profile base input physical).2 := by
    rw [profile_equation]
    omega
  have bincluded : (WordHashCommonBackendBatchPhysicalCharge.profile base 4 (afterInput base input physical) (erased base input physical)).2≤
      (profile base input physical).2 := by
    rw [profile_equation]
    omega
  have scaled:=Nat.le_trans first (Nat.mul_le_mul_left WordHashCommonBackendControlErasePhysicalCharge.factor eincluded)
  have last:=Nat.le_trans batch (Nat.mul_le_mul_left WordHashCommonBackendBatchPhysicalCharge.factor bincluded)
  simp only [WordHashCommonBackendOwnedScheduledErase.charge]
  unfold factor
  rw [Nat.add_mul]
  omega

theorem native_run_charge (width : Nat) (base : Word width) (state : State width) (ready : Ready width state)
    (hword : 7<2^width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    (WordHashCommonBackendOwnedScheduledErase.run width base state ready hword).2≤factor*(profile base input physical).2 := by
  have actual:=WordHashCommonBackendOwnedScheduledErase.run_correct_cost width base state ready hword input physical h cache owned
  exact Nat.le_trans actual.2.2.2.2 (charge base hword input physical)
end DynamicLexBFS.WordHashCommonBackendScheduledErasePhysicalCharge
