module
public import WordHashCommonBackendCPUInitialEntry

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCoreAfterEntry
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedMigrating (Edit)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedCoreSpec (Spec)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUOwnedCoreBody.run WordHashCommonBackendCPUOwnedCoreBody.profile
  WordHashCommonBackendCPUOwnedCoreBody.bound

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : Live dataWidth) (valid : Valid dataWidth state)
    (hword : 7<2^dataWidth) (view : State dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view)
    (control : WordHashCommonBackendControlState.Rep view.current.control
      (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core)
        (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core))
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical)) :
    Spec dataWidth (WordHashCommonBackendCPUOwnedCoreBody.run dataWidth base edit state valid hword)
      (WordHashCommonBackendOwnedCore.reference base edit physical) (WordHashCommonBackendOwnedCore.outputInput base edit physical) ∧
      (WordHashCommonBackendCPUOwnedCoreBody.profile dataWidth base edit state valid hword).2≤
        WordHashCommonBackendCPUOwnedCoreBody.bound dataWidth base edit (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical)
          (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core := by
  have initial:=control
  rw [WordHashCommonBackendOwnedCore.entry_control dataWidth physical] at initial
  have body:=WordHashCommonBackendCPUOwnedCoreBody.correct_cost dataWidth base edit state valid hword view
    (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical) (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core
    bank initial cache owned (WordHashCommonBackendOwnedCore.entry_current dataWidth physical)
  rw [WordHashCommonBackendOwnedCore.body_reference dataWidth base edit physical] at body
  simpa only [WordHashCommonBackendOwnedCore.outputInput] using body

end DynamicLexBFS.WordHashCommonBackendCPUCoreAfterEntry
