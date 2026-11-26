module
public import WordHashCommonBackendCPUCallbackCore

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCallbackStack
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUCallbackContinuation (logicalAfter)
attribute [local irreducible] WordHashCommonLayout.width
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

theorem staged (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (represented : Rep dataWidth physical.core.memory logical)
    (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendRepresentation.Rep dataWidth (WordHashCommonBackendCPUCallbackCore.staged dataWidth physical logical) reference ∧
    Cache dataWidth (WordHashCommonBackendCPUCallbackCore.staged dataWidth physical logical) := by
  obtain ⟨typed,typedRep,store⟩:=original.memory
  have restored:=WordHashCommonBackendCPUCache.restore_ready dataWidth physical logical represented typed typedRep cache
  exact ⟨⟨⟨typed,restored.1,store⟩,original.fields⟩,restored.2⟩

theorem ready (dataWidth : Nat) (entry : WordHashCommonFamily.Entry)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    let after:=logicalAfter dataWidth entry physical logical
    let updated:={reference with core:={reference.core with store:=
      (WordHashCommonSource.reference (WordHashCommonFamily.source entry) reference.core.store).1}}
    Rep dataWidth (WordHashCommonBackendCPUCallback.run dataWidth entry physical).1.core.memory after ∧
    WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth after) updated ∧
    Cache dataWidth (backend dataWidth after) ∧
    (WordHashCommonBackendCPUCallback.run dataWidth entry physical).2≤WordHashCommonROMNativeCall.allowance+55 := by
  have initial:=staged dataWidth physical logical represented reference original cache
  have source:=WordHashCommonBackendRepresentation.callback_refines dataWidth entry
    (WordHashCommonBackendCPUCallbackCore.staged dataWidth physical logical) reference initial.1 initial.2
  have core:=WordHashCommonBackendCPUCallbackCore.reference_correct dataWidth entry physical logical represented reference.core
    (WordHashCommonBackendCore.full_core dataWidth _ _ original) cache
  refine ⟨core.1,?_,core.2.2.2.1,core.2.2.2.2⟩
  rw [WordHashCommonBackendCPUCallbackCore.same_callback]
  exact source.1

theorem stored_reference (dataWidth : Nat) (entry : WordHashCommonFamily.Entry)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUStoredReference.Rep dataWidth (WordHashCommonBackendCPUCallback.run dataWidth entry physical).1.core.memory
      {reference with core:={reference.core with store:=
        (WordHashCommonSource.reference (WordHashCommonFamily.source entry) reference.core.store).1}} ∧
    (WordHashCommonBackendCPUCallback.run dataWidth entry physical).2≤WordHashCommonROMNativeCall.allowance+55 := by
  have actual:=ready dataWidth entry physical logical represented reference original cache
  exact ⟨WordHashCommonBackendCPUStoredReference.transport dataWidth _
    (logicalAfter dataWidth entry physical logical) actual.1 _ actual.2.1,actual.2.2.2⟩

end DynamicLexBFS.WordHashCommonBackendCPUCallbackStack
