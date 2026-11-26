module
public import WordHashCommonBackendCPUBankUnlink
public import WordHashCommonBackendEraseStages

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUFrameLeaves
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUUnlinkLeaves (Stable)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem callback_stable (dataWidth : Nat) (entry : WordHashCommonFamily.Entry)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : State dataWidth) :
    Stable dataWidth logical (WordHashCommonBackendCPUCallbackContinuation.logicalAfter dataWidth entry physical logical) := rfl

theorem callback_correct_cost (dataWidth : Nat) (entry : WordHashCommonFamily.Entry) (state : Live dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (WordHashCommonBackendCPUCoreCallback.run dataWidth entry state).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashCommonBackendCPUCoreCallback.expected entry reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧
      (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback entry)) state.val).2≤WordHashCommonROMNativeCall.allowance+55 := by
  have actual:=WordHashCommonBackendCPUCoreCallback.correct_cost dataWidth entry state logical reference bank core cache
  exact ⟨_,actual.1,actual.2.1,actual.2.2.1,callback_stable _ _ _ _,actual.2.2.2⟩

end DynamicLexBFS.WordHashCommonBackendCPUFrameLeaves
