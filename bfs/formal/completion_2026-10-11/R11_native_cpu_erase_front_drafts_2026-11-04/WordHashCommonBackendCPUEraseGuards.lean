module
public import WordHashCommonBackendCPUEraseFront

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUEraseGuards
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUUnlinkLeaves (Stable)

def missing (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth × Bool :=
  (WordHashCommonBackendCPUPairGuard.run dataWidth (.register (.packet false .answerTag)) (.literal 0) .equal state)

def loadMissing (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth × Bool :=
  (WordHashCommonBackendCPUPairGuard.run dataWidth (.register (.packet false .nodeTag)) (.literal 0) .equal state)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem missing_meaning (dataWidth : Nat) (reference : WordHashPhysicalStack.State dataWidth) :
    WordHashCommonBackendGuard.reference .equal
      (WordHashCommonBackendPairGuard.meaning (.register (.packet false .answerTag)) reference)
      (WordHashCommonBackendPairGuard.meaning (.literal 0) reference)=WordHashInteriorStore.test WordHashWordErase.missing reference.store := by
  rw [WordHashInteriorStore.test_refinement]
  rfl

theorem load_missing_meaning (dataWidth : Nat) (reference : WordHashPhysicalStack.State dataWidth) :
    WordHashCommonBackendGuard.reference .equal
      (WordHashCommonBackendPairGuard.meaning (.register (.packet false .nodeTag)) reference)
      (WordHashCommonBackendPairGuard.meaning (.literal 0) reference)=WordHashInteriorStore.test WordHashWordErase.loadMissing reference.store := by
  rw [WordHashInteriorStore.test_refinement]
  rfl

theorem missing_correct_cost (dataWidth : Nat) (state : Live dataWidth) (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (missing dataWidth state).1.val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) reference ∧ Cache dataWidth (backend dataWidth following) ∧
      Stable dataWidth logical following ∧ (missing dataWidth state).2=WordHashInteriorStore.test WordHashWordErase.missing reference.store ∧
      WordHashCommonBackendCPUPairGuard.charge dataWidth (.register (.packet false .answerTag)) (.literal 0) .equal state≤117 := by
  have actual:=WordHashCommonBackendCPUUnlinkLeaves.pair_correct_cost dataWidth (.register (.packet false .answerTag)) (.literal 0) state logical reference bank core cache
  rw [missing_meaning] at actual
  exact actual

theorem load_missing_correct_cost (dataWidth : Nat) (state : Live dataWidth) (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (loadMissing dataWidth state).1.val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) reference ∧ Cache dataWidth (backend dataWidth following) ∧
      Stable dataWidth logical following ∧ (loadMissing dataWidth state).2=WordHashInteriorStore.test WordHashWordErase.loadMissing reference.store ∧
      WordHashCommonBackendCPUPairGuard.charge dataWidth (.register (.packet false .nodeTag)) (.literal 0) .equal state≤117 := by
  have actual:=WordHashCommonBackendCPUUnlinkLeaves.pair_correct_cost dataWidth (.register (.packet false .nodeTag)) (.literal 0) state logical reference bank core cache
  rw [load_missing_meaning] at actual
  exact actual

end DynamicLexBFS.WordHashCommonBackendCPUEraseGuards
