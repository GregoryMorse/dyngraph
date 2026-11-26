module
public import WordHashCommonBackendOwnedTransfer
public import WordHashCommonBackendOwnedEraseRetention

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedCallerContext
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)

def SameContext {dataWidth : Nat} (before after : Input dataWidth) : Prop :=
  after.frame=before.frame ∧ after.packet=before.packet ∧ after.limit=before.limit

theorem transfer_same_context (dataWidth : Nat) (base : Word dataWidth) (before after : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (same : SameContext before after) :
    WordHashPhysicalControl.transfer base.val after.limit after.frame after.packet physical=
      WordHashPhysicalControl.transfer base.val before.limit before.frame before.packet physical := by
  rw [same.1,same.2.1,same.2.2]

theorem erase_output_context (dataWidth : Nat) (base : Word dataWidth) (destination : Bool)
    (key : WordHashCommonBackendOwnedInput.Operand) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    SameContext input (WordHashCommonBackendOwnedControlErase.outputInput base destination key input physical) := by
  have h:=WordHashCommonBackendOwnedEraseRetention.output_fields dataWidth base destination key input physical
  exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem dual_output_context (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    SameContext input (WordHashCommonBackendOwnedDual.outputInput base input physical) := by
  unfold WordHashCommonBackendOwnedDual.outputInput WordHashCommonBackendOwnedDualAfterPut.outputInput SameContext
  split
  · exact ⟨rfl,rfl,rfl⟩
  · exact erase_output_context dataWidth base false WordHashCommonBackendOwnedDualSuccess.retainedKey input
      (WordHashCommonBackendOwnedDualSuccess.recorded (WordHashCommonBackendOwnedDual.placed base input physical))

theorem captured_output_context (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    SameContext input (WordHashCommonBackendOwnedCapturedDual.outputInput base input physical) := by
  exact dual_output_context dataWidth base (WordHashCommonBackendOwnedRecordCapture.outputInput input physical) physical

theorem checked_output_context (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    SameContext input (WordHashCommonBackendOwnedTransferAfterLoad.outputInput base input physical) := by
  unfold WordHashCommonBackendOwnedTransferAfterLoad.outputInput SameContext
  split
  · exact ⟨rfl,rfl,rfl⟩
  · exact captured_output_context dataWidth base input physical

theorem transfer_output_context (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    SameContext input (WordHashCommonBackendOwnedTransfer.outputInput base input physical) :=
  checked_output_context dataWidth base input (WordHashCommonBackendOwnedTransfer.loadedReference base input physical)

end DynamicLexBFS.WordHashCommonBackendOwnedCallerContext
