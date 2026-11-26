module
public import WordHashCommonBackendCPUInitialBoot

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInitialCounters
open WordHashCommonROMLayout (layout budget)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def raw (dataWidth : Nat) (state : Live dataWidth) : WordHashCommonMetadataMachine.State (layout dataWidth budget) :=
  {state.val with core:=WordHashCommonPrimitive.run (WordHashCommonBackendCPUProgram.compile
    (WordHashCommonBackendCPUInitialCounterCode.code dataWidth WordHashCommonBackendControlState.counters)) state.val.core}

def profile (dataWidth : Nat) (state : Live dataWidth) : WordHashCommonMetadataMachine.State (layout dataWidth budget) × Nat :=
  let actual:=WordHashCommonPrimitive.execute (WordHashCommonBackendCPUProgram.compile
    (WordHashCommonBackendCPUInitialCounterCode.code dataWidth WordHashCommonBackendControlState.counters)) state.val.core
  ({state.val with core:=actual.1},actual.2.length)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendControlInit.boot WordHashCommonBackendCPUInitialCounterCode.code

theorem profile_correct_cost (dataWidth : Nat) (state : Live dataWidth) (view : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) physical) (cache : Cache dataWidth (backend dataWidth view)) :
    let following:=WordHashCommonBackendCPUContextCounterCode.lift dataWidth view (WordHashCommonBackendControlInit.boot dataWidth view.current.control).1
    Rep dataWidth (profile dataWidth state).1.core.memory following ∧
      WordHashCommonBackendControlState.Rep following.current.control (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical) ∧
      Cache dataWidth (backend dataWidth following) ∧ (profile dataWidth state).2≤192 := by
  have effects:=WordHashCommonBackendCPUInitialCounterCode.effect_cost dataWidth WordHashCommonBackendControlState.counters view
  have actual:=WordHashCommonBackendCPUProgram.correct_cost dataWidth
    (WordHashCommonBackendCPUInitialCounterCode.code dataWidth WordHashCommonBackendControlState.counters) state.val.core view bank
    (WordHashCommonBackendCPUInitialCounterCode.safe dataWidth WordHashCommonBackendControlState.counters view physical core cache)
  rw [effects.1] at actual
  have specification:=WordHashCommonBackendControlInit.initialize_refines dataWidth view.current.control physical core cache
  unfold WordHashCommonBackendControlInit.boot at specification ⊢
  have bounded:=Nat.le_trans actual.2 (Nat.mul_le_mul_left 8 (Nat.le_trans effects.2 specification.2.2))
  have scalar (count : Nat) (h : count≤8*24) : count≤192 := by as_aux_lemma => omega
  exact ⟨actual.1,specification.1,specification.2.1,scalar _ bounded⟩

theorem erasure (dataWidth : Nat) (state : Live dataWidth) : (profile dataWidth state).1=raw dataWidth state := by
  simp only [profile,raw,WordHashCommonPrimitive.execute_erasure]

theorem ready (dataWidth : Nat) (state : Live dataWidth) : WordHashCommonBackendCPULookupRound.Ready dataWidth (raw dataWidth state) := by
  obtain ⟨view,physical,bank,core,cache⟩:=state.property
  have actual:=profile_correct_cost dataWidth state view physical bank core cache
  rw [erasure] at actual
  exact ⟨WordHashCommonBackendCPUContextCounterCode.lift dataWidth view (WordHashCommonBackendControlInit.boot dataWidth view.current.control).1,
    physical,actual.1,actual.2.1.1,actual.2.2.1⟩

def run (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth := ⟨raw dataWidth state,ready dataWidth state⟩

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (view : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) physical) (cache : Cache dataWidth (backend dataWidth view))
    (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth state) input (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical) ∧
      (profile dataWidth state).2≤192 := by
  have actual:=profile_correct_cost dataWidth state view physical bank core cache
  rw [erasure] at actual
  exact ⟨⟨WordHashCommonBackendCPUContextCounterCode.lift dataWidth view (WordHashCommonBackendControlInit.boot dataWidth view.current.control).1,
    actual.1,actual.2.1,actual.2.2.1,owned⟩,actual.2.2.2⟩

theorem valid_after (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth state) := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ _
    (correct_cost dataWidth state view input physical.core bank control.1 cache owned).1

end DynamicLexBFS.WordHashCommonBackendCPUInitialCounters
