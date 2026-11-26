module
public import WordHashCommonBackendCPUCoreList

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCoreCallback
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUCallbackContinuation (logicalAfter)

def expected {dataWidth : Nat} (entry : WordHashCommonFamily.Entry) (reference : WordHashPhysicalStack.State dataWidth) :=
  {reference with store:=(WordHashCommonSource.reference (WordHashCommonFamily.source entry) reference.store).1}

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

theorem profile_ready (dataWidth : Nat) (entry : WordHashCommonFamily.Entry)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback entry)) physical).1.core.memory
      (logicalAfter dataWidth entry physical logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (logicalAfter dataWidth entry physical logical)) (expected entry reference) ∧
    Cache dataWidth (backend dataWidth (logicalAfter dataWidth entry physical logical)) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback entry)) physical).2≤WordHashCommonROMNativeCall.allowance+55 := by
  have actual:=WordHashCommonBackendCPUCallbackCore.reference_correct dataWidth entry physical logical represented reference original cache
  exact ⟨actual.1,actual.2.1,actual.2.2.2.1,actual.2.2.2.2⟩

theorem ready_state (dataWidth : Nat) (entry : WordHashCommonFamily.Entry) (state : Live dataWidth) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth
      (WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendCPUTarget.compile (.callback entry)) state.val) := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  have actual:=profile_ready dataWidth entry state.val logical reference bank core cache
  rw [WordHashCommonBackendCPUTargetRuntime.erasure] at actual
  exact ⟨logicalAfter dataWidth entry state.val logical,expected entry reference,actual.1,actual.2.1,actual.2.2.1⟩

def run (dataWidth : Nat) (entry : WordHashCommonFamily.Entry) (state : Live dataWidth) : Live dataWidth :=
  ⟨WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendCPUTarget.compile (.callback entry)) state.val,ready_state dataWidth entry state⟩

theorem erasure (dataWidth : Nat) (entry : WordHashCommonFamily.Entry) (state : Live dataWidth) :
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback entry)) state.val).1=(run dataWidth entry state).val :=
  WordHashCommonBackendCPUTargetRuntime.erasure _ _

theorem correct_cost (dataWidth : Nat) (entry : WordHashCommonFamily.Entry) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (run dataWidth entry state).val.core.memory (logicalAfter dataWidth entry state.val logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (logicalAfter dataWidth entry state.val logical)) (expected entry reference) ∧
    Cache dataWidth (backend dataWidth (logicalAfter dataWidth entry state.val logical)) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback entry)) state.val).2≤WordHashCommonROMNativeCall.allowance+55 := by
  have actual:=profile_ready dataWidth entry state.val logical reference represented original cache
  rw [erasure] at actual
  exact actual

theorem kernel_result (dataWidth : Nat) (base : Word dataWidth) (kernel : WordHashBankFootprint.Kernel)
    (reference : WordHashPhysicalStack.State dataWidth) : expected (.kernel kernel) reference=WordHashPhysicalLoops.kernelRaw base.val kernel reference := by
  rw [expected,WordHashCommonBackendLookupStep.kernel_store,WordHashPhysicalLoops.kernelRaw,WordHashPhysicalStack.execute_eq_direct]
  rfl

theorem caller_result (dataWidth : Nat) (entry : WordHashCommonFamily.Caller) (reference : WordHashPhysicalStack.State dataWidth) :
    expected (.caller entry) reference=WordHashPhysicalCaller.raw (WordHashCommonFamily.callerCode entry) reference := by
  rw [expected,WordHashCommonBackendCaller.caller_store]
  rfl

end DynamicLexBFS.WordHashCommonBackendCPUCoreCallback
