module
public import WordHashCommonBackendControlUnlinkPhysicalCharge
public import WordHashCommonBackendOwnedProtectedUnlink

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendProtectedUnlinkPhysicalCharge
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedInput (Operand meaning Ready)
open WordHashCommonBackendOwnedEraseUnlink (Stable)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep value)
open WordHashCommonBackendCounterResult (headCounter liveCounter)
open WordHashCommonBackendRepresentation (Cache)

def profile {width : Nat} (base : Word width) (again destination : Bool) (key : Operand)
    (input : Input width) (physical : WordHashPhysicalControl.State width) :=
  WordHashPhysicalEraseCallCost.protectedProfile again base.val input.limit input.frame destination
    (value physical (headCounter destination)) (value physical (liveCounter destination)) input.packet
    (meaning key input physical) physical.core

def factor : Nat := 448+WordHashCommonBackendControlUnlinkPhysicalCharge.factor

theorem saved_profile {width : Nat} (base : Word width) (again destination : Bool) (key : Operand)
    (input : Input width) (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendControlUnlinkPhysicalCharge.profile base destination key input
        (WordHashCommonBackendOwnedStack.reference base (WordHashPhysicalErase.savedCode again) physical)=
      let pushed:=WordHashStackPhase.runProfile base.val (WordHashPhysicalErase.savedCode again) physical.core
      WordHashPhysicalEraseCallCost.unlinkProfile base.val input.limit input.frame destination
        (value physical (headCounter destination)) (value physical (liveCounter destination)) input.packet
        (meaning key input physical) pushed.1 := by
  unfold WordHashCommonBackendControlUnlinkPhysicalCharge.profile
  rw [WordHashCommonBackendOwnedProtectedUnlink.saved_meaning]
  dsimp only
  rw [WordHashPhysicalStack.run_phase_erasure]
  rfl

theorem profile_positive {width : Nat} (base : Word width) (again destination : Bool) (key : Operand)
    (input : Input width) (physical : WordHashPhysicalControl.State width) :
    1≤(profile base again destination key input physical).2 := by
  dsimp only [profile,WordHashPhysicalEraseCallCost.protectedProfile]
  omega

theorem charge {width : Nat} (base : Word width) (again destination : Bool) (key : Operand)
    (stable : Stable key) (input : Input width) (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendOwnedProtectedUnlink.charge base again destination key input physical≤
      factor*(profile base again destination key input physical).2 := by
  have child:=WordHashCommonBackendControlUnlinkPhysicalCharge.charge base destination key stable input
    (WordHashCommonBackendOwnedStack.reference base (WordHashPhysicalErase.savedCode again) physical)
  have included : (WordHashCommonBackendControlUnlinkPhysicalCharge.profile base destination key input
      (WordHashCommonBackendOwnedStack.reference base (WordHashPhysicalErase.savedCode again) physical)).2≤
      (profile base again destination key input physical).2 := by
    rw [saved_profile base again destination key input physical]
    dsimp only [profile,WordHashPhysicalEraseCallCost.protectedProfile]
    omega
  have scaled:=Nat.le_trans child (Nat.mul_le_mul_left WordHashCommonBackendControlUnlinkPhysicalCharge.factor included)
  have fixedPart : 448≤448*(profile base again destination key input physical).2 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 448 (profile_positive base again destination key input physical)
  unfold WordHashCommonBackendOwnedProtectedUnlink.charge
  calc
    _=448+WordHashCommonBackendOwnedEraseUnlink.charge base destination key input
        (WordHashCommonBackendOwnedStack.reference base (WordHashPhysicalErase.savedCode again) physical) := by omega
    _≤448+WordHashCommonBackendControlUnlinkPhysicalCharge.factor*(profile base again destination key input physical).2 := Nat.add_le_add_left scaled _
    _≤448*(profile base again destination key input physical).2+
        WordHashCommonBackendControlUnlinkPhysicalCharge.factor*(profile base again destination key input physical).2 := Nat.add_le_add_right fixedPart _
    _=factor*(profile base again destination key input physical).2 := by rw [←Nat.add_mul];rfl

theorem native_run_charge (width : Nat) (base : Word width) (again destination : Bool) (key : Operand)
    (stable : Stable key) (state : State width) (ready : Ready width state) (hword : 7<2^width)
    (input : Input width) (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    (WordHashCommonBackendOwnedProtectedUnlink.run width base again destination key state ready hword).2≤
      factor*(profile base again destination key input physical).2 := by
  have actual:=WordHashCommonBackendOwnedProtectedUnlink.run_correct_cost width base again destination key state ready hword input physical h cache owned
  exact Nat.le_trans actual.2.2.2.2 (charge base again destination key stable input physical)
end DynamicLexBFS.WordHashCommonBackendProtectedUnlinkPhysicalCharge
