module
public import WordHashCommonBackendInsidePhysicalCharge
public import WordHashPhysicalEraseCostNormalization
public import WordHashCommonBackendOwnedControlErase
public import WordHashPhysicalControlFrontCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendControlErasePhysicalCharge
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedInput (Operand meaning Ready)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep value)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCounterResult (headCounter liveCounter)
open WordHashCommonBackendOwnedMaterialized (selectedFrame)
open WordHashCommonBackendOwnedEraseUnlink (Stable)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance

def profile {width : Nat} (base : Word width) (destination : Bool) (key : Operand)
    (input : Input width) (physical : WordHashPhysicalControl.State width) :=
  WordHashPhysicalControlFrontCost.eraseProfile base.val input.limit input.frame destination
    (value physical (headCounter destination)) (value physical (liveCounter destination)) input.packet
    (meaning key input physical) physical.core

def fixed : Nat := WordHashCommonBackendOwnedControlErase.refreshBound+(174+WordHashCommonBackendOwnedHashed.bodyBound)

def factor : Nat := fixed+WordHashCommonBackendInsidePhysicalCharge.factor*WordHashPhysicalFrameCostNormalization.factor

theorem profile_positive {width : Nat} (base : Word width) (destination : Bool) (key : Operand)
    (input : Input width) (physical : WordHashPhysicalControl.State width) :
    1≤(profile base destination key input physical).2 := by
  dsimp only [profile,WordHashPhysicalControlFrontCost.eraseProfile]
  omega

theorem inner_included {width : Nat} (base : Word width) (destination : Bool) (key : Operand)
    (stable : Stable key) (input : Input width) (physical : WordHashPhysicalControl.State width) :
    (WordHashPhysicalEraseCost.insideProfile base.val input.limit (selectedFrame destination input physical) destination input.packet
      (WordHashCommonBackendOwnedControlErase.preparedReference destination key input physical).core).2≤
      (profile base destination key input physical).2 := by
  rw [WordHashCommonBackendOwnedControlErase.prepared_core width destination key stable input physical]
  dsimp only [profile,WordHashPhysicalControlFrontCost.eraseProfile,WordHashPhysicalEraseCost.eraseProfile]
  simp only [WordHashPhysicalBankCost.refresh_erasure,WordHashCommonBackendOwnedEraseUnlink.refresh_frame,
    WordHashPhysicalBankCost.hashed_erasure]
  dsimp only [WordHashCommonBackendOwnedRefresh.reference]
  omega

theorem charge {width : Nat} (base : Word width) (destination : Bool) (key : Operand)
    (stable : Stable key) (input : Input width) (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendOwnedControlErase.charge base destination key input physical≤
      factor*(profile base destination key input physical).2 := by
  let prepared:=WordHashCommonBackendOwnedControlErase.preparedReference destination key input physical
  let prior : WordHashHeapPut.State width:=⟨physical.core.store.heap,value physical (headCounter destination),value physical (liveCounter destination)⟩
  have child:=WordHashCommonBackendInsidePhysicalCharge.charge base destination input prepared
  have normalized:=WordHashPhysicalEraseCostNormalization.inside_charge width base.val input.limit input.frame destination prior input.packet prepared.core
  change (WordHashCommonBackendInsidePhysicalCharge.profile base destination input prepared).2≤
    WordHashPhysicalFrameCostNormalization.factor*(WordHashPhysicalEraseCost.insideProfile base.val input.limit
      (selectedFrame destination input physical) destination input.packet prepared.core).2 at normalized
  have transferred:=Nat.le_trans child (Nat.mul_le_mul_left WordHashCommonBackendInsidePhysicalCharge.factor normalized)
  rw [←Nat.mul_assoc] at transferred
  have scaled:=Nat.le_trans transferred (Nat.mul_le_mul_left
    (WordHashCommonBackendInsidePhysicalCharge.factor*WordHashPhysicalFrameCostNormalization.factor)
    (inner_included base destination key stable input physical))
  have fixedPart : fixed≤fixed*(profile base destination key input physical).2 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left fixed (profile_positive base destination key input physical)
  calc
    WordHashCommonBackendOwnedControlErase.charge base destination key input physical=
        fixed+WordHashCommonBackendOwnedInside.charge base destination input prepared := by
      dsimp only [WordHashCommonBackendOwnedControlErase.charge,WordHashCommonBackendOwnedControlErase.stageCharge,
        prepared,WordHashCommonBackendOwnedControlErase.preparedReference,fixed]
      omega
    _≤fixed+(WordHashCommonBackendInsidePhysicalCharge.factor*WordHashPhysicalFrameCostNormalization.factor)*
        (profile base destination key input physical).2 := Nat.add_le_add_left scaled _
    _≤fixed*(profile base destination key input physical).2+
        (WordHashCommonBackendInsidePhysicalCharge.factor*WordHashPhysicalFrameCostNormalization.factor)*
          (profile base destination key input physical).2 := Nat.add_le_add_right fixedPart _
    _=factor*(profile base destination key input physical).2 := by rw [←Nat.add_mul];rfl

theorem native_run_charge (width : Nat) (base : Word width) (destination : Bool) (key : Operand)
    (stable : Stable key) (state : State width) (ready : Ready width state) (hword : 7<2^width)
    (input : Input width) (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    (WordHashCommonBackendOwnedControlErase.run width base destination key state ready hword).2≤
      factor*(profile base destination key input physical).2 := by
  have actual:=WordHashCommonBackendOwnedControlErase.run_correct_cost width base destination key state ready hword input physical h cache owned
  exact Nat.le_trans actual.2.2.2 (charge base destination key stable input physical)
end DynamicLexBFS.WordHashCommonBackendControlErasePhysicalCharge
