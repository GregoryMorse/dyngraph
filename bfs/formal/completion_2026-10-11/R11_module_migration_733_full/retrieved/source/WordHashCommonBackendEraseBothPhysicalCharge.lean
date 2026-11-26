module
public import WordHashCommonBackendControlErasePhysicalCharge
public import WordHashCommonBackendOwnedEraseBoth
public import WordHashPhysicalControlCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendEraseBothPhysicalCharge
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedDualSuccess (retainedKey)
open WordHashCommonBackendOwnedEraseBoth (first firstInput)
open WordHashCommonBackendControlErasePhysicalCharge (factor)

def profile {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :=
  WordHashPhysicalControlCost.eraseBothProfile base.val input.limit input.frame input.packet input.value physical

theorem second_profile {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendControlErasePhysicalCharge.profile base true retainedKey (firstInput base input physical) (first base input physical)=
      let removed:=WordHashPhysicalControlFrontCost.eraseProfile base.val input.limit input.frame false physical.oldHead physical.oldCount
        input.packet input.value physical.core
      WordHashPhysicalControlFrontCost.eraseProfile base.val input.limit input.frame true physical.newHead physical.newCount
        input.packet input.value removed.1.state := by
  have retained:=WordHashCommonBackendOwnedEraseRetention.output_fields width base false retainedKey input physical
  change (firstInput base input physical).frame=input.frame ∧ (firstInput base input physical).packet=input.packet ∧
    (firstInput base input physical).limit=input.limit ∧ (firstInput base input physical).value=input.value ∧
    (firstInput base input physical).next=input.next at retained
  have old:=WordHashCommonBackendOwnedOtherCounters.packed_reference width base false retainedKey True.intro input physical
  change first base input physical=_ at old
  change WordHashPhysicalControlFrontCost.eraseProfile base.val (firstInput base input physical).limit (firstInput base input physical).frame true
    (first base input physical).newHead (first base input physical).newCount (firstInput base input physical).packet
    (firstInput base input physical).value (first base input physical).core=_
  rw [retained.1,retained.2.1,retained.2.2.1,retained.2.2.2.1,old]
  simp only [WordHashPhysicalControlFrontCost.erase_erasure]
  rfl

theorem profile_equation {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    (profile base input physical).2=
      (WordHashCommonBackendControlErasePhysicalCharge.profile base false retainedKey input physical).2+
        (WordHashCommonBackendControlErasePhysicalCharge.profile base true retainedKey (firstInput base input physical) (first base input physical)).2+96 := by
  rw [second_profile]
  rfl

theorem profile_positive {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) : 1≤(profile base input physical).2 := by
  rw [profile_equation]
  omega

theorem charge {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendOwnedEraseBoth.charge base input physical≤factor*(profile base input physical).2 := by
  have firstBound:=WordHashCommonBackendControlErasePhysicalCharge.charge base false retainedKey True.intro input physical
  have secondBound:=WordHashCommonBackendControlErasePhysicalCharge.charge base true retainedKey True.intro
    (firstInput base input physical) (first base input physical)
  have combined:=Nat.add_le_add firstBound secondBound
  rw [←Nat.mul_add] at combined
  exact Nat.le_trans combined (Nat.mul_le_mul_left factor (by rw [profile_equation];omega))

theorem native_run_charge (width : Nat) (base : Word width) (state : State width) (ready : Ready width state)
    (hword : 7<2^width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    (WordHashCommonBackendOwnedEraseBoth.run width base state ready hword).2≤factor*(profile base input physical).2 := by
  have actual:=WordHashCommonBackendOwnedEraseBoth.run_correct_cost width base state ready hword input physical h cache owned
  exact Nat.le_trans actual.2.2.2 (charge base input physical)
end DynamicLexBFS.WordHashCommonBackendEraseBothPhysicalCharge
