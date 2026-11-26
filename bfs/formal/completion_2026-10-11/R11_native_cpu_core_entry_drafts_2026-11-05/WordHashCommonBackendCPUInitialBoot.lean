module
public import WordHashCommonBackendCPUInitialBootCode

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInitialBoot
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def raw (dataWidth : Nat) (state : Live dataWidth) : WordHashCommonMetadataMachine.State (layout dataWidth budget) :=
  {state.val with core:=WordHashCommonPrimitive.run (WordHashCommonBackendCPUProgram.compile
    (WordHashCommonBackendCPUInitialBootCode.code dataWidth)) state.val.core}

def profile (dataWidth : Nat) (state : Live dataWidth) : WordHashCommonMetadataMachine.State (layout dataWidth budget) × Nat :=
  let actual:=WordHashCommonPrimitive.execute (WordHashCommonBackendCPUProgram.compile
    (WordHashCommonBackendCPUInitialBootCode.code dataWidth)) state.val.core
  ({state.val with core:=actual.1},actual.2.length)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendOwnedCaller.boot WordHashCommonBackendCPUInitialBootCode.code

theorem profile_correct_cost (dataWidth : Nat) (state : Live dataWidth) (view : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) physical) (cache : Cache dataWidth (backend dataWidth view)) :
    let following:=(WordHashCommonBackendOwnedCaller.boot dataWidth view).1
    Rep dataWidth (profile dataWidth state).1.core.memory following ∧
      WordHashCommonBackendControlState.Rep following.current.control (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical) ∧
      Cache dataWidth (backend dataWidth following) ∧ OwnedRep following (WordHashCommonBackendIncomingBuild.input physical) ∧
      following.current.limit=WordHashCommonRAM.data (layout dataWidth budget) (WordHashCommonBackendArgumentStage.limit physical) ∧
      (profile dataWidth state).2≤1864 := by
  have effects:=WordHashCommonBackendCPUInitialBootCode.effect_cost dataWidth view
  have actual:=WordHashCommonBackendCPUProgram.correct_cost dataWidth (WordHashCommonBackendCPUInitialBootCode.code dataWidth)
    state.val.core view bank (WordHashCommonBackendCPUInitialBootCode.safe dataWidth view physical core cache)
  rw [effects.1] at actual
  have specification:=WordHashCommonBackendOwnedCaller.boot_correct_cost dataWidth view physical core cache
  have bounded:=Nat.le_trans actual.2 (Nat.mul_le_mul_left 8 (Nat.le_trans effects.2 specification.2.2.2.2))
  have scalar (count : Nat) (h : count≤8*233) : count≤1864 := by as_aux_lemma => omega
  exact ⟨actual.1,specification.1,specification.2.1,specification.2.2.1,specification.2.2.2.1,scalar _ bounded⟩

theorem erasure (dataWidth : Nat) (state : Live dataWidth) : (profile dataWidth state).1=raw dataWidth state := by
  simp only [profile,raw,WordHashCommonPrimitive.execute_erasure]

theorem ready (dataWidth : Nat) (state : Live dataWidth) : WordHashCommonBackendCPULookupRound.Ready dataWidth (raw dataWidth state) := by
  obtain ⟨view,physical,bank,core,cache⟩:=state.property
  have actual:=profile_correct_cost dataWidth state view physical bank core cache
  rw [erasure] at actual
  exact ⟨(WordHashCommonBackendOwnedCaller.boot dataWidth view).1,physical,actual.1,actual.2.1.1,actual.2.2.1⟩

def run (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth := ⟨raw dataWidth state,ready dataWidth state⟩

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (view : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) physical) (cache : Cache dataWidth (backend dataWidth view)) :
    Result dataWidth (run dataWidth state) (WordHashCommonBackendIncomingBuild.input physical)
      (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical) ∧
      (WordHashCommonBackendOwnedCaller.boot dataWidth view).1.current.limit=
        WordHashCommonRAM.data (layout dataWidth budget) (WordHashCommonBackendArgumentStage.limit physical) ∧
      (profile dataWidth state).2≤1864 := by
  have actual:=profile_correct_cost dataWidth state view physical bank core cache
  rw [erasure] at actual
  exact ⟨⟨(WordHashCommonBackendOwnedCaller.boot dataWidth view).1,actual.1,actual.2.1,actual.2.2.1,actual.2.2.2.1⟩,
    actual.2.2.2.2.1,actual.2.2.2.2.2⟩

theorem valid_after (dataWidth : Nat) (state : Live dataWidth) : Valid dataWidth (run dataWidth state) := by
  obtain ⟨view,physical,bank,core,cache⟩:=state.property
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ _
    (correct_cost dataWidth state view physical bank core cache).1

end DynamicLexBFS.WordHashCommonBackendCPUInitialBoot
