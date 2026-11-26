module
public import WordHashCommonBackendOwnedUnlinkPhysicalCharge
public import WordHashCommonBackendOwnedEraseUnlink
public import WordHashPhysicalEraseCallCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendControlUnlinkPhysicalCharge
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedInput (Operand meaning Ready)
open WordHashCommonBackendOwnedEraseUnlink (Stable)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep value)
open WordHashCommonBackendCounterResult (headCounter liveCounter)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance

def profile {width : Nat} (base : Word width) (destination : Bool) (key : Operand)
    (input : Input width) (physical : WordHashPhysicalControl.State width) :=
  WordHashPhysicalEraseCallCost.unlinkProfile base.val input.limit input.frame destination
    (value physical (headCounter destination)) (value physical (liveCounter destination)) input.packet
    (meaning key input physical) physical.core

def refreshBound : Nat := 174+(474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)

def factor : Nat := refreshBound+WordHashCommonBackendOwnedUnlinkPhysicalCharge.factor

theorem refreshed_profile {width : Nat} (base : Word width) (destination : Bool) (key : Operand)
    (stable : Stable key) (input : Input width) (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendOwnedUnlinkPhysicalCharge.profile base destination key input
        (WordHashCommonBackendOwnedRefresh.reference destination input physical)=
      let refreshed:=WordHashPhysicalBankCost.refreshProfile input.frame destination
        (value physical (headCounter destination)) (value physical (liveCounter destination)) input.packet physical.core
      WordHashPhysicalBankCost.unlinkProfile base.val input.limit (WordHashFlatABI.view refreshed.1.store).frame destination
        input.packet (meaning key input physical) refreshed.1 := by
  unfold WordHashCommonBackendOwnedUnlinkPhysicalCharge.profile
  rw [WordHashCommonBackendOwnedEraseUnlink.selected_after_refresh,
    WordHashCommonBackendOwnedEraseUnlink.stable_meaning width destination key stable input physical]
  dsimp only
  rw [WordHashPhysicalBankCost.refresh_erasure,WordHashCommonBackendOwnedEraseUnlink.refresh_frame]
  rfl

theorem profile_positive {width : Nat} (base : Word width) (destination : Bool) (key : Operand)
    (input : Input width) (physical : WordHashPhysicalControl.State width) :
    1≤(profile base destination key input physical).2 := by
  dsimp only [profile,WordHashPhysicalEraseCallCost.unlinkProfile]
  omega

theorem charge {width : Nat} (base : Word width) (destination : Bool) (key : Operand)
    (stable : Stable key) (input : Input width) (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendOwnedEraseUnlink.charge base destination key input physical≤
      factor*(profile base destination key input physical).2 := by
  have child:=WordHashCommonBackendOwnedUnlinkPhysicalCharge.charge base destination key input
    (WordHashCommonBackendOwnedRefresh.reference destination input physical)
  have included : (WordHashCommonBackendOwnedUnlinkPhysicalCharge.profile base destination key input
      (WordHashCommonBackendOwnedRefresh.reference destination input physical)).2≤
      (profile base destination key input physical).2 := by
    rw [refreshed_profile base destination key stable input physical]
    dsimp only [profile,WordHashPhysicalEraseCallCost.unlinkProfile]
    omega
  have scaled:=Nat.le_trans child (Nat.mul_le_mul_left WordHashCommonBackendOwnedUnlinkPhysicalCharge.factor included)
  have fixedPart : refreshBound≤refreshBound*(profile base destination key input physical).2 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left refreshBound (profile_positive base destination key input physical)
  change refreshBound+WordHashCommonBackendOwnedUnlink.charge base destination key input
    (WordHashCommonBackendOwnedRefresh.reference destination input physical)≤_
  calc
    _≤refreshBound+WordHashCommonBackendOwnedUnlinkPhysicalCharge.factor*(profile base destination key input physical).2 :=
      Nat.add_le_add_left scaled _
    _≤refreshBound*(profile base destination key input physical).2+
        WordHashCommonBackendOwnedUnlinkPhysicalCharge.factor*(profile base destination key input physical).2 := Nat.add_le_add_right fixedPart _
    _=factor*(profile base destination key input physical).2 := by rw [←Nat.add_mul];rfl

theorem native_run_charge (width : Nat) (base : Word width) (destination : Bool) (key : Operand)
    (stable : Stable key) (state : State width) (ready : Ready width state) (hword : 7<2^width)
    (input : Input width) (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    (WordHashCommonBackendOwnedEraseUnlink.run width base destination key state ready hword).2≤
      factor*(profile base destination key input physical).2 := by
  have actual:=WordHashCommonBackendOwnedEraseUnlink.run_correct_cost width base destination key state ready hword input physical h cache owned
  exact Nat.le_trans actual.2.2.2.2 (charge base destination key stable input physical)
end DynamicLexBFS.WordHashCommonBackendControlUnlinkPhysicalCharge
