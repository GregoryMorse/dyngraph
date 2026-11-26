module
public import WordHashCommonBackendOwnedPutPhysicalCharge
public import WordHashCommonBackendOwnedControlPut
public import WordHashPhysicalControlFrontCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendControlPutPhysicalCharge
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedInput (Operand meaning Ready)
open WordHashCommonBackendOwnedEraseUnlink (Stable)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep value)
open WordHashCommonBackendCounterResult (headCounter liveCounter)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance

def profile {width : Nat} (base : Word width) (destination : Bool) (key payload : Operand)
    (input : Input width) (physical : WordHashPhysicalControl.State width) :=
  WordHashPhysicalControlFrontCost.putProfile base.val input.limit input.frame destination
    (value physical (headCounter destination)) (value physical (liveCounter destination)) input.packet
    (meaning key input physical) (meaning payload input physical) physical.core

def factor : Nat := WordHashCommonBackendOwnedControlPut.refreshBound+WordHashCommonBackendOwnedPutPhysicalCharge.factor

theorem refreshed_profile {width : Nat} (base : Word width) (destination : Bool) (key payload : Operand)
    (keyStable : Stable key) (valueStable : Stable payload) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendOwnedPutPhysicalCharge.profile base destination key payload input
        (WordHashCommonBackendOwnedRefresh.reference destination input physical)=
      let refreshed:=WordHashPhysicalBankCost.refreshProfile input.frame destination
        (value physical (headCounter destination)) (value physical (liveCounter destination)) input.packet physical.core
      WordHashPhysicalBankCost.putProfile base.val input.limit (WordHashFlatABI.view refreshed.1.store).frame destination
        input.packet (meaning key input physical) (meaning payload input physical) refreshed.1 := by
  unfold WordHashCommonBackendOwnedPutPhysicalCharge.profile
  rw [WordHashCommonBackendOwnedEraseUnlink.selected_after_refresh,
    WordHashCommonBackendOwnedEraseUnlink.stable_meaning width destination key keyStable input physical,
    WordHashCommonBackendOwnedEraseUnlink.stable_meaning width destination payload valueStable input physical]
  dsimp only
  rw [WordHashPhysicalBankCost.refresh_erasure,WordHashCommonBackendOwnedEraseUnlink.refresh_frame]
  rfl

theorem profile_positive {width : Nat} (base : Word width) (destination : Bool) (key payload : Operand)
    (input : Input width) (physical : WordHashPhysicalControl.State width) :
    1≤(profile base destination key payload input physical).2 := by
  dsimp only [profile,WordHashPhysicalControlFrontCost.putProfile]
  omega

theorem charge {width : Nat} (base : Word width) (destination : Bool) (key payload : Operand)
    (keyStable : Stable key) (valueStable : Stable payload) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendOwnedControlPut.charge base destination key payload input physical≤
      factor*(profile base destination key payload input physical).2 := by
  have child:=WordHashCommonBackendOwnedPutPhysicalCharge.prepared_charge base destination key payload input
    (WordHashCommonBackendOwnedRefresh.reference destination input physical)
  have included : (WordHashCommonBackendOwnedPutPhysicalCharge.profile base destination key payload input
      (WordHashCommonBackendOwnedRefresh.reference destination input physical)).2≤
      (profile base destination key payload input physical).2 := by
    rw [refreshed_profile base destination key payload keyStable valueStable input physical]
    dsimp only [profile,WordHashPhysicalControlFrontCost.putProfile]
    omega
  have scaled:=Nat.le_trans child (Nat.mul_le_mul_left WordHashCommonBackendOwnedPutPhysicalCharge.factor included)
  have fixedPart : WordHashCommonBackendOwnedControlPut.refreshBound≤
      WordHashCommonBackendOwnedControlPut.refreshBound*(profile base destination key payload input physical).2 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left WordHashCommonBackendOwnedControlPut.refreshBound
      (profile_positive base destination key payload input physical)
  unfold WordHashCommonBackendOwnedControlPut.charge WordHashCommonBackendOwnedControlPut.stageCharge
  calc
    _≤WordHashCommonBackendOwnedControlPut.refreshBound+
        WordHashCommonBackendOwnedPutPhysicalCharge.factor*(profile base destination key payload input physical).2 :=
      Nat.add_le_add_left scaled _
    _≤WordHashCommonBackendOwnedControlPut.refreshBound*(profile base destination key payload input physical).2+
        WordHashCommonBackendOwnedPutPhysicalCharge.factor*(profile base destination key payload input physical).2 :=
      Nat.add_le_add_right fixedPart _
    _=factor*(profile base destination key payload input physical).2 := by rw [←Nat.add_mul];rfl

theorem native_run_charge (width : Nat) (base : Word width) (destination : Bool) (key payload : Operand)
    (keyStable : Stable key) (valueStable : Stable payload) (state : State width) (ready : Ready width state)
    (hword : 7<2^width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    (WordHashCommonBackendOwnedControlPut.run width base destination key payload state ready hword).2≤
      factor*(profile base destination key payload input physical).2 := by
  have actual:=WordHashCommonBackendOwnedControlPut.run_correct_cost width base destination key payload state ready hword
    input physical h cache owned
  exact Nat.le_trans actual.2.2.2 (charge base destination key payload keyStable valueStable input physical)
end DynamicLexBFS.WordHashCommonBackendControlPutPhysicalCharge
