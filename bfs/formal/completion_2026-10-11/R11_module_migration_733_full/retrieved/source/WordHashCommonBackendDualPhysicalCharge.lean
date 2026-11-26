module
public import WordHashCommonBackendControlPutPhysicalCharge
public import WordHashCommonBackendControlErasePhysicalCharge
public import WordHashCommonBackendOwnedDual
public import WordHashPhysicalControlCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendDualPhysicalCharge
attribute [local irreducible] WordHashPhysicalControl.put WordHashPhysicalControl.erase
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedInput (Operand Ready)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedEraseUnlink (Stable)
open WordHashCommonBackendOwnedDualSuccess (retainedKey retainedValue recorded)
open WordHashCommonBackendOwnedDual (placed)

def profile {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :=
  WordHashPhysicalControlCost.dualProfile base.val input.limit input.frame input.packet input.value input.next physical

def factor : Nat := WordHashCommonBackendControlPutPhysicalCharge.factor+
  WordHashCommonBackendControlErasePhysicalCharge.factor+28

theorem raw_charge {width : Nat} (base : Word width) (destination : Bool) (key payload : Operand)
    (keyStable : Stable key) (valueStable : Stable payload) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendOwnedRawControlPut.charge base destination key payload input physical≤
      WordHashCommonBackendControlPutPhysicalCharge.factor*
        (WordHashCommonBackendControlPutPhysicalCharge.profile base destination key payload input physical).2 := by
  have bounded:=WordHashCommonBackendControlPutPhysicalCharge.charge base destination key payload keyStable valueStable input physical
  have included : WordHashCommonBackendOwnedRawControlPut.charge base destination key payload input physical≤
      WordHashCommonBackendOwnedControlPut.charge base destination key payload input physical := by
    dsimp only [WordHashCommonBackendOwnedRawControlPut.charge,WordHashCommonBackendOwnedRawControlPut.stageCharge,
      WordHashCommonBackendOwnedControlPut.charge,WordHashCommonBackendOwnedControlPut.stageCharge]
    omega
  exact Nat.le_trans included bounded

theorem placed_state {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    placed base input physical=
      {physical with core:=WordHashPhysicalControl.put base.val input.limit input.frame true physical.newHead physical.newCount input.packet input.value input.next physical.core} :=
  WordHashCommonBackendOwnedRawControlPut.reference_exact width base true retainedKey retainedValue
    True.intro True.intro input physical

theorem erase_profile {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendControlErasePhysicalCharge.profile base false retainedKey input (recorded (placed base input physical))=
      WordHashPhysicalControlFrontCost.eraseProfile base.val input.limit input.frame false physical.oldHead physical.oldCount
        input.packet input.value
        (WordHashCommonBackendControlPutPhysicalCharge.profile base true retainedKey retainedValue input physical).1 := by
  unfold WordHashCommonBackendControlErasePhysicalCharge.profile
  rw [placed_state]
  simp only [WordHashCommonBackendControlPutPhysicalCharge.profile,WordHashPhysicalControlFrontCost.put_erasure]
  rfl

theorem profile_equation {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    (profile base input physical).2=
      if WordHashCommonBackendOwnedDualGuard.missing (placed base input physical) then
        (WordHashCommonBackendControlPutPhysicalCharge.profile base true retainedKey retainedValue input physical).2+64
      else
        (WordHashCommonBackendControlPutPhysicalCharge.profile base true retainedKey retainedValue input physical).2+
          (WordHashCommonBackendControlErasePhysicalCharge.profile base false retainedKey input (recorded (placed base input physical))).2+96 := by
  rw [erase_profile]
  dsimp only [profile,WordHashPhysicalControlCost.dualProfile,WordHashCommonBackendControlPutPhysicalCharge.profile]
  simp only [placed_state,WordHashCommonBackendOwnedDualGuard.missing,WordHashPhysicalControlFrontCost.put_erasure,decide_eq_true_eq]
  split <;> simp_all <;> rfl

theorem profile_positive {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) : 1≤(profile base input physical).2 := by
  rw [profile_equation]
  split <;> omega

theorem charge {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendOwnedDual.charge base input physical≤factor*(profile base input physical).2 := by
  have putBound:=raw_charge base true retainedKey retainedValue True.intro True.intro input physical
  have putIncluded : (WordHashCommonBackendControlPutPhysicalCharge.profile base true retainedKey retainedValue input physical).2≤
      (profile base input physical).2 := by
    rw [profile_equation]
    split <;> omega
  have firstBound:=Nat.le_trans putBound (Nat.mul_le_mul_left WordHashCommonBackendControlPutPhysicalCharge.factor putIncluded)
  have fixedPart : 28≤28*(profile base input physical).2 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 28 (profile_positive base input physical)
  by_cases missing : WordHashCommonBackendOwnedDualGuard.missing (placed base input physical)=true
  · simp only [WordHashCommonBackendOwnedDual.charge,WordHashCommonBackendOwnedDualAfterPut.charge,missing,ite_true]
    unfold factor
    rw [Nat.add_mul,Nat.add_mul]
    omega
  · have erased:=WordHashCommonBackendControlErasePhysicalCharge.charge base false retainedKey True.intro input (recorded (placed base input physical))
    have eraseIncluded : (WordHashCommonBackendControlErasePhysicalCharge.profile base false retainedKey input (recorded (placed base input physical))).2≤
        (profile base input physical).2 := by
      rw [profile_equation]
      simp only [missing,Bool.false_eq_true,ite_false]
      omega
    have lastBound:=Nat.le_trans erased (Nat.mul_le_mul_left WordHashCommonBackendControlErasePhysicalCharge.factor eraseIncluded)
    simp only [WordHashCommonBackendOwnedDual.charge,WordHashCommonBackendOwnedDualAfterPut.charge,
      WordHashCommonBackendOwnedDualSuccess.charge,missing,Bool.false_eq_true,ite_false]
    unfold factor
    rw [Nat.add_mul,Nat.add_mul]
    omega

theorem native_run_charge (width : Nat) (base : Word width) (state : State width) (ready : Ready width state)
    (hword : 7<2^width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    (WordHashCommonBackendOwnedDual.run width base state ready hword).2≤factor*(profile base input physical).2 := by
  have actual:=WordHashCommonBackendOwnedDual.run_correct_cost width base state ready hword input physical h cache owned
  exact Nat.le_trans actual.2.2.2.2 (charge base input physical)
end DynamicLexBFS.WordHashCommonBackendDualPhysicalCharge
