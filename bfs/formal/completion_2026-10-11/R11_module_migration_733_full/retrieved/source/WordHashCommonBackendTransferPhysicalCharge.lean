module
public import WordHashCommonBackendDualPhysicalCharge
public import WordHashCommonBackendOwnedTransfer

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendTransferPhysicalCharge
attribute [local irreducible] WordHashPhysicalControl.load WordHashPhysicalControl.put WordHashPhysicalControl.erase
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedTransfer (loadedReference)

def profile {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :=
  WordHashPhysicalControlCost.transferProfile base.val input.limit input.frame input.packet physical

def fixed : Nat := WordHashCommonBackendOwnedTransferLoad.bound+28

def factor : Nat := fixed+WordHashCommonBackendDualPhysicalCharge.factor

theorem loaded_state {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    loadedReference base input physical=
      {physical with core:=(WordHashPhysicalControlFrontCost.loadProfile base.val input.limit input.frame input.packet physical).1} := by
  rw [WordHashPhysicalControlFrontCost.load_erasure]
  exact WordHashCommonBackendOwnedTransferLoad.reference_exact width base input physical

theorem captured_profile {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendDualPhysicalCharge.profile base (WordHashCommonBackendOwnedRecordCapture.outputInput input physical) physical=
      WordHashPhysicalControlCost.dualProfile base.val input.limit input.frame input.packet
        (physical.core.store.registers (.packet false .key)) (physical.core.store.registers (.packet false .value)) physical := rfl

theorem profile_equation {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    (profile base input physical).2=
      (WordHashPhysicalControlFrontCost.loadProfile base.val input.limit input.frame input.packet physical).2+
        WordHashWordProgram.testWork WordHashWordTransfer.missing+32+
        if WordHashCommonBackendOwnedTransferAfterLoad.missing (loadedReference base input physical) then 0 else
          (WordHashCommonBackendDualPhysicalCharge.profile base
            (WordHashCommonBackendOwnedRecordCapture.outputInput input (loadedReference base input physical))
            (loadedReference base input physical)).2+64 := by
  rw [captured_profile,loaded_state]
  dsimp only [profile,WordHashPhysicalControlCost.transferProfile,WordHashCommonBackendOwnedTransferAfterLoad.missing]
  have key_eq : (WordHashInteriorStore.machine
      (WordHashPhysicalControlFrontCost.loadProfile base.val input.limit input.frame input.packet physical).1.store).packet.key=
      (WordHashPhysicalControlFrontCost.loadProfile base.val input.limit input.frame input.packet physical).1.store.registers (.packet false .key) := rfl
  have value_eq : (WordHashInteriorStore.machine
      (WordHashPhysicalControlFrontCost.loadProfile base.val input.limit input.frame input.packet physical).1.store).packet.value=
      (WordHashPhysicalControlFrontCost.loadProfile base.val input.limit input.frame input.packet physical).1.store.registers (.packet false .value) := rfl
  rw [key_eq,value_eq]
  split <;> simp_all <;> omega

theorem profile_positive {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) : 1≤(profile base input physical).2 := by
  rw [profile_equation]
  omega

theorem charge {width : Nat} (base : Word width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendOwnedTransfer.charge base input physical≤factor*(profile base input physical).2 := by
  have fixedPart : fixed≤fixed*(profile base input physical).2 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left fixed (profile_positive base input physical)
  by_cases missing : WordHashCommonBackendOwnedTransferAfterLoad.missing (loadedReference base input physical)=true
  · simp only [WordHashCommonBackendOwnedTransfer.charge,WordHashCommonBackendOwnedTransferAfterLoad.charge,missing,ite_true]
    unfold factor
    rw [Nat.add_mul]
    unfold fixed at fixedPart ⊢
    omega
  · have child:=WordHashCommonBackendDualPhysicalCharge.charge base
      (WordHashCommonBackendOwnedRecordCapture.outputInput input (loadedReference base input physical))
      (loadedReference base input physical)
    have included : (WordHashCommonBackendDualPhysicalCharge.profile base
        (WordHashCommonBackendOwnedRecordCapture.outputInput input (loadedReference base input physical))
        (loadedReference base input physical)).2≤(profile base input physical).2 := by
      rw [profile_equation]
      simp only [missing,Bool.false_eq_true,ite_false]
      omega
    have scaled:=Nat.le_trans child (Nat.mul_le_mul_left WordHashCommonBackendDualPhysicalCharge.factor included)
    simp only [WordHashCommonBackendOwnedTransfer.charge,WordHashCommonBackendOwnedTransferAfterLoad.charge,
      WordHashCommonBackendOwnedCapturedDual.charge,missing,Bool.false_eq_true,ite_false]
    unfold factor
    rw [Nat.add_mul]
    unfold fixed at fixedPart ⊢
    omega

theorem native_run_charge (width : Nat) (base : Word width) (state : State width) (ready : Ready width state)
    (hword : 7<2^width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    (WordHashCommonBackendOwnedTransfer.run width base state ready hword).2≤factor*(profile base input physical).2 := by
  have actual:=WordHashCommonBackendOwnedTransfer.run_correct_cost width base state ready hword input physical h cache owned
  exact Nat.le_trans actual.2.2.2.2 (charge base input physical)
end DynamicLexBFS.WordHashCommonBackendTransferPhysicalCharge
