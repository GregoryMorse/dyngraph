module
public import WordHashCommonBackendControlErasePhysicalCharge
public import WordHashCommonBackendOwnedSingleErase
public import WordHashPhysicalCoreCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendSingleErasePhysicalCharge
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedDualSuccess (retainedKey)

def profile {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :=
  let removed:=WordHashPhysicalControlFrontCost.eraseProfile base.val input.limit input.frame false
    physical.oldHead physical.oldCount input.packet input.value physical.core
  let out:=WordHashPhysicalCoreCost.finishEraseProfile input.frame removed.1
  (out.1,removed.2+out.2+16)

def factor : Nat := WordHashCommonBackendControlErasePhysicalCharge.factor+(WordHashCommonBackendOwnedSingleFrame.bound+1)

theorem profile_positive {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) : 1≤(profile base input physical).2 := by
  dsimp only [profile]
  omega

theorem charge {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendOwnedSingleErase.charge base input physical≤factor*(profile base input physical).2 := by
  have child:=WordHashCommonBackendControlErasePhysicalCharge.charge base false retainedKey True.intro input physical
  have included : (WordHashCommonBackendControlErasePhysicalCharge.profile base false retainedKey input physical).2≤
      (profile base input physical).2 := by
    change (WordHashPhysicalControlFrontCost.eraseProfile base.val input.limit input.frame false
      physical.oldHead physical.oldCount input.packet input.value physical.core).2≤_
    dsimp only [profile]
    omega
  have scaled:=Nat.le_trans child (Nat.mul_le_mul_left WordHashCommonBackendControlErasePhysicalCharge.factor included)
  have fixedPart : WordHashCommonBackendOwnedSingleFrame.bound+1≤
      (WordHashCommonBackendOwnedSingleFrame.bound+1)*(profile base input physical).2 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (WordHashCommonBackendOwnedSingleFrame.bound+1) (profile_positive base input physical)
  unfold WordHashCommonBackendOwnedSingleErase.charge factor
  rw [Nat.add_mul]
  omega

theorem native_run_charge (width : Nat) (base : Word width) (state : State width) (ready : Ready width state)
    (hword : 7<2^width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    (WordHashCommonBackendOwnedSingleErase.run width base state ready hword).2≤factor*(profile base input physical).2 := by
  have actual:=WordHashCommonBackendOwnedSingleErase.run_correct_cost width base state ready hword input physical h cache owned
  exact Nat.le_trans actual.2.2.2.2.2 (charge base input physical)

theorem body_profile {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (inactive : input.frame.tag.val≠1)
    (head : physical.oldHead=input.frame.head) (count : physical.oldCount=input.frame.count) :
    profile base input physical=WordHashPhysicalCoreCost.bodyProfile base.val input.limit input.frame input.packet
      (.erase input.value) physical.core := by
  unfold profile WordHashPhysicalCoreCost.bodyProfile
  rw [ite_eq_right inactive,head,count]
end DynamicLexBFS.WordHashCommonBackendSingleErasePhysicalCharge
