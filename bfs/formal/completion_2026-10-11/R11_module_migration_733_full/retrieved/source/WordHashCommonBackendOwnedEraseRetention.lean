module
public import WordHashCommonBackendOwnedControlErase

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedEraseRetention
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedInput (Operand)

theorem output_fields (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    let after:=WordHashCommonBackendOwnedControlErase.outputInput base destination key input physical
    after.frame=input.frame ∧ after.packet=input.packet ∧ after.limit=input.limit ∧
      after.value=input.value ∧ after.next=input.next := by
  unfold WordHashCommonBackendOwnedControlErase.outputInput WordHashCommonBackendOwnedInside.outputInput
  dsimp only
  split
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · unfold WordHashCommonBackendOwnedInside.afterLoadInput
    split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end DynamicLexBFS.WordHashCommonBackendOwnedEraseRetention
