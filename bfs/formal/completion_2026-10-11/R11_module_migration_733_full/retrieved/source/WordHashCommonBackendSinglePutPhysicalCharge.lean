module
public import WordHashCommonBackendControlPutPhysicalCharge
public import WordHashCommonBackendOwnedSinglePut
public import WordHashPhysicalCoreCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendSinglePutPhysicalCharge
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedDualSuccess (retainedKey retainedValue)

def profile {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :=
  let placed:=WordHashPhysicalControlFrontCost.putProfile base.val input.limit input.frame false
    physical.oldHead physical.oldCount input.packet input.value input.next physical.core
  let out:=WordHashPhysicalCoreCost.finishPutProfile input.frame placed.1
  (out.1,placed.2+out.2+16)

def factor : Nat := WordHashCommonBackendControlPutPhysicalCharge.factor+WordHashCommonBackendOwnedSingleFrame.bound+16

theorem profile_positive {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) : 1≤(profile base input physical).2 := by
  dsimp only [profile]
  omega

theorem charge {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendOwnedSinglePut.charge base input physical≤factor*(profile base input physical).2 := by
  have child:=WordHashCommonBackendControlPutPhysicalCharge.charge base false retainedKey retainedValue
    True.intro True.intro input physical
  have included : (WordHashCommonBackendControlPutPhysicalCharge.profile base false retainedKey retainedValue input physical).2≤
      (profile base input physical).2 := by
    change (WordHashPhysicalControlFrontCost.putProfile base.val input.limit input.frame false
      physical.oldHead physical.oldCount input.packet input.value input.next physical.core).2≤_
    dsimp only [profile]
    omega
  have scaled:=Nat.le_trans child (Nat.mul_le_mul_left WordHashCommonBackendControlPutPhysicalCharge.factor included)
  have fixedPart : WordHashCommonBackendOwnedSingleFrame.bound+16≤
      (WordHashCommonBackendOwnedSingleFrame.bound+16)*(profile base input physical).2 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (WordHashCommonBackendOwnedSingleFrame.bound+16)
      (profile_positive base input physical)
  unfold WordHashCommonBackendOwnedSinglePut.charge
  calc
    _=WordHashCommonBackendOwnedControlPut.charge base false retainedKey retainedValue input physical+
        (WordHashCommonBackendOwnedSingleFrame.bound+16) := by omega
    _≤WordHashCommonBackendControlPutPhysicalCharge.factor*(profile base input physical).2+
        (WordHashCommonBackendOwnedSingleFrame.bound+16) := Nat.add_le_add_right scaled _
    _≤WordHashCommonBackendControlPutPhysicalCharge.factor*(profile base input physical).2+
        (WordHashCommonBackendOwnedSingleFrame.bound+16)*(profile base input physical).2 := Nat.add_le_add_left fixedPart _
    _=factor*(profile base input physical).2 := by rw [←Nat.add_mul];unfold factor;rw [Nat.add_assoc]

theorem native_run_charge (width : Nat) (base : Word width) (state : State width) (ready : Ready width state)
    (hword : 7<2^width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    (WordHashCommonBackendOwnedSinglePut.run width base state ready hword).2≤factor*(profile base input physical).2 := by
  have actual:=WordHashCommonBackendOwnedSinglePut.run_correct_cost width base state ready hword input physical h cache owned
  exact Nat.le_trans actual.2.2.2.2.2 (charge base input physical)

theorem body_profile {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (inactive : input.frame.tag.val≠1)
    (head : physical.oldHead=input.frame.head) (count : physical.oldCount=input.frame.count) :
    profile base input physical=WordHashPhysicalCoreCost.bodyProfile base.val input.limit input.frame input.packet
      (.put input.value input.next) physical.core := by
  unfold profile WordHashPhysicalCoreCost.bodyProfile
  rw [ite_eq_right inactive,head,count]
end DynamicLexBFS.WordHashCommonBackendSinglePutPhysicalCharge
