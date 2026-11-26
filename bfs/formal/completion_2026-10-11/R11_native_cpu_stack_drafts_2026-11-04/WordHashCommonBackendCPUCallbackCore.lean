module
public import WordHashCommonBackendCPUShiftCaller

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCallbackCore
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUCallbackContinuation (Ready logicalAfter)
attribute [local irreducible] WordHashCommonLayout.width
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

def staged (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) : WordHashCommonBackendMachine.State dataWidth :=
  {backend dataWidth logical with machine:=WordHashCommonBackendCPUCallback.restored dataWidth physical}

theorem initial_ready (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (represented : Rep dataWidth physical.core.memory logical)
    (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ typed, Ready dataWidth physical logical typed ∧ typed.core.store=reference.store := by
  obtain ⟨address,value,hr⟩:=original
  obtain ⟨typed,typedRep,store⟩:=hr.memory
  exact ⟨typed,⟨represented,typedRep,cache⟩,store⟩

theorem staged_ready (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (represented : Rep dataWidth physical.core.memory logical)
    (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCore.CoreRep dataWidth (staged dataWidth physical logical) reference ∧
    Cache dataWidth (staged dataWidth physical logical) := by
  obtain ⟨address,value,hr⟩:=original
  obtain ⟨typed,typedRep,store⟩:=hr.memory
  have restored:=WordHashCommonBackendCPUCache.restore_ready dataWidth physical logical represented typed typedRep cache
  exact ⟨⟨address,value,⟨⟨typed,restored.1,store⟩,hr.fields⟩⟩,restored.2⟩

theorem same_callback (dataWidth : Nat) (entry : WordHashCommonFamily.Entry)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :
    backend dataWidth (logicalAfter dataWidth entry physical logical)=
      (WordHashCommonBackendMachine.execute (.callback entry) (staged dataWidth physical logical)).1 := rfl

theorem reference_correct (dataWidth : Nat) (entry : WordHashCommonFamily.Entry)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    let after:=logicalAfter dataWidth entry physical logical
    let updated:={reference with store:=(WordHashCommonSource.reference (WordHashCommonFamily.source entry) reference.store).1}
    Rep dataWidth (WordHashCommonBackendCPUCallback.run dataWidth entry physical).1.core.memory after ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth after) updated ∧
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (WordHashCommonBackendCPUCallback.run dataWidth entry physical).1.core.memory updated ∧
    Cache dataWidth (backend dataWidth after) ∧
    (WordHashCommonBackendCPUCallback.run dataWidth entry physical).2≤WordHashCommonROMNativeCall.allowance+55 := by
  obtain ⟨typed,ready,_⟩:=initial_ready dataWidth physical logical represented reference original cache
  have stagedReady:=staged_ready dataWidth physical logical represented reference original cache
  have source:=WordHashCommonBackendCore.callback_refines dataWidth entry (staged dataWidth physical logical)
    reference stagedReady.1 stagedReady.2
  have actual:=WordHashCommonBackendCPUCallback.representation dataWidth entry physical logical represented typed ready.2.1 ready.2.2
  have core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (logicalAfter dataWidth entry physical logical))
      {reference with store:=(WordHashCommonSource.reference (WordHashCommonFamily.source entry) reference.store).1} := by
    rw [same_callback]
    exact source.1
  have nextCache : Cache dataWidth (backend dataWidth (logicalAfter dataWidth entry physical logical)) := by
    rw [same_callback]
    exact source.2.1
  refine ⟨actual,core,WordHashCommonBackendCPUStoredCore.transport dataWidth _
    (logicalAfter dataWidth entry physical logical) actual _ core,nextCache,?_⟩
  rw [WordHashCommonBackendCPUCallback.run_charge]
  have bound : (WordHashCommonBackendCPUCallback.called dataWidth entry physical).2≤WordHashCommonROMNativeCall.allowance := source.2.2
  omega

theorem installed_reference (dataWidth : Nat) (entry : WordHashCommonFamily.Entry)
    (hardware : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    let initial:={hardware with core:={hardware.core with memory:=
      (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).1}}
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (WordHashCommonBackendCPUCallback.run dataWidth entry initial).1.core.memory
      {reference with store:=(WordHashCommonSource.reference (WordHashCommonFamily.source entry) reference.store).1} ∧
    (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).2+
      (WordHashCommonBackendCPUCallback.run dataWidth entry initial).2≤WordHashCommonROMNativeCall.allowance+140 := by
  let initial:={hardware with core:={hardware.core with memory:=
    (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).1}}
  have actual:=reference_correct dataWidth entry initial logical (WordHashCommonBackendCPUInstructions.installed_rep dataWidth logical)
    reference original cache
  refine ⟨actual.2.2.1,?_⟩
  change (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).2+
    (WordHashCommonBackendCPUCallback.run dataWidth entry initial).2≤WordHashCommonROMNativeCall.allowance+140
  rw [WordHashCommonBackendCPUStorage.install_count]
  have bound:=actual.2.2.2.2
  omega

end DynamicLexBFS.WordHashCommonBackendCPUCallbackCore
