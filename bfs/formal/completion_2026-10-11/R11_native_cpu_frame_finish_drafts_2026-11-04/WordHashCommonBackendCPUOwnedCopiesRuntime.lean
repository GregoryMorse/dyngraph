module
public import WordHashCommonBackendCPUOwnedEraseBoth
public import WordHashCommonBackendOwnedFinishDual

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedCopiesRuntime
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUOwnedFrames (Result)

def raw (dataWidth : Nat) (state : Live dataWidth) : WordHashCommonMetadataMachine.State (layout dataWidth budget) :=
  {state.val with core:=(WordHashCommonPrimitive.run
    (WordHashCommonBackendCPUProgram.compile (WordHashCommonBackendCPUProgram.ownedCopies dataWidth WordHashCommonBackendIngress.sources)) state.val.core)}

def profile (dataWidth : Nat) (state : Live dataWidth) : WordHashCommonMetadataMachine.State (layout dataWidth budget) × Nat :=
  let actual:=WordHashCommonPrimitive.execute
    (WordHashCommonBackendCPUProgram.compile (WordHashCommonBackendCPUProgram.ownedCopies dataWidth WordHashCommonBackendIngress.sources)) state.val.core
  ({state.val with core:=actual.1},actual.2.length)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem profile_correct_cost (dataWidth : Nat) (state : Live dataWidth) (logical : State dataWidth)
    (reference : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    let following:=(WordHashCommonBackendOwnedCaller.copies dataWidth WordHashCommonBackendIngress.sources logical).1
    Rep dataWidth (profile dataWidth state).1.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) reference ∧
      Cache dataWidth (backend dataWidth following) ∧ (profile dataWidth state).2≤232 := by
  have actual:=WordHashCommonBackendCPUProgram.correct_cost dataWidth
    (WordHashCommonBackendCPUProgram.ownedCopies dataWidth WordHashCommonBackendIngress.sources) state.val.core logical bank
    (WordHashCommonBackendCPUProgram.owned_copies_safe dataWidth WordHashCommonBackendIngress.sources logical)
  rw [WordHashCommonBackendCPUProgram.owned_copies_logical,WordHashCommonBackendOwnedCaller.copies_count,
    WordHashCommonBackendIngress.sources_length] at actual
  have current:=WordHashCommonBackendOwnedCaller.copies_current dataWidth WordHashCommonBackendIngress.sources logical
  refine ⟨actual.1,?_,?_,actual.2⟩
  · change WordHashCommonBackendCore.CoreRep dataWidth
      (WordHashCommonBackendOwnedCaller.copies dataWidth WordHashCommonBackendIngress.sources logical).1.current.control.bank.bank.backend reference
    rw [current]
    exact core
  · change Cache dataWidth
      (WordHashCommonBackendOwnedCaller.copies dataWidth WordHashCommonBackendIngress.sources logical).1.current.control.bank.bank.backend
    rw [current]
    exact cache

theorem erasure (dataWidth : Nat) (state : Live dataWidth) : (profile dataWidth state).1=raw dataWidth state := by
  simp only [profile,raw,WordHashCommonPrimitive.execute_erasure]

theorem ready (dataWidth : Nat) (state : Live dataWidth) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth (raw dataWidth state) := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  have actual:=profile_correct_cost dataWidth state logical reference bank core cache
  rw [erasure] at actual
  exact ⟨(WordHashCommonBackendOwnedCaller.copies dataWidth WordHashCommonBackendIngress.sources logical).1,
    reference,actual.1,actual.2.1,actual.2.2.1⟩

def run (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth := ⟨raw dataWidth state,ready dataWidth state⟩

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (logical : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (bank : Rep dataWidth state.val.core.memory logical)
    (control : WordHashCommonBackendControlState.Rep logical.current.control physical) (cache : Cache dataWidth (backend dataWidth logical))
    (seen : WordHashCommonBackendIngress.InputRep logical.current.control.bank.bank input) :
    Result dataWidth (run dataWidth state) input physical ∧ (profile dataWidth state).2≤232 := by
  have actual:=profile_correct_cost dataWidth state logical physical.core bank control.1 cache
  rw [erasure] at actual
  let following:=(WordHashCommonBackendOwnedCaller.copies dataWidth WordHashCommonBackendIngress.sources logical).1
  have current : following.current=logical.current:=WordHashCommonBackendOwnedCaller.copies_current dataWidth WordHashCommonBackendIngress.sources logical
  have owned : OwnedRep following input := by
    intro source
    have copied:=WordHashCommonBackendOwnedCaller.copies_owned dataWidth WordHashCommonBackendIngress.sources logical source
    rw [ite_eq_left (WordHashCommonBackendIngress.sources_complete source)] at copied
    exact copied.trans (seen source)
  have represented : WordHashCommonBackendControlState.Rep following.current.control physical := by rw [current];exact control
  exact ⟨⟨following,actual.1,represented,actual.2.2.1,owned⟩,actual.2.2.2⟩

end DynamicLexBFS.WordHashCommonBackendCPUOwnedCopiesRuntime
