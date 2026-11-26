module
public import WordHashCommonBackendCPUOwnedMaterialized

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCounterResultCode
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUProgram (Program logical Safe)
open WordHashCommonBackendCounterResult (headCounter liveCounter)
open WordHashCommonBackendCPUContextCounterCode (instruction lift)

def code (dataWidth : Nat) (destination : Bool) : Program dataWidth :=
  .sequence (instruction dataWidth (.packet true .nodeTag) (headCounter destination))
    (instruction dataWidth (.packet true .fuel) (liveCounter destination))

def after (dataWidth : Nat) (destination : Bool) (state : State dataWidth) : State dataWidth :=
  lift dataWidth state (WordHashCommonBackendCounterResult.profile dataWidth destination state.current.control).1

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem effects_cost (dataWidth : Nat) (destination : Bool) (state : State dataWidth) :
    (logical (code dataWidth destination) state).1=after dataWidth destination state ∧
      (logical (code dataWidth destination) state).2≤(WordHashCommonBackendCounterResult.profile dataWidth destination state.current.control).2 := by
  have first:=WordHashCommonBackendCPUContextCounterCode.instruction_effect_cost dataWidth (.packet true .nodeTag) (headCounter destination) state
  have tail:=WordHashCommonBackendCPUContextCounterCode.instruction_effect_cost dataWidth (.packet true .fuel) (liveCounter destination)
    (lift dataWidth state (WordHashCommonBackendCounterOps.instruction dataWidth (.packet true .nodeTag) (headCounter destination) state.current.control).1)
  constructor
  · change (logical (instruction dataWidth (.packet true .fuel) (liveCounter destination))
      (logical (instruction dataWidth (.packet true .nodeTag) (headCounter destination)) state).1).1=_
    rw [first.1,tail.1]
    rfl
  · change (logical (instruction dataWidth (.packet true .nodeTag) (headCounter destination)) state).2+
      (logical (instruction dataWidth (.packet true .fuel) (liveCounter destination))
        (logical (instruction dataWidth (.packet true .nodeTag) (headCounter destination)) state).1).2≤_
    rw [first.1]
    exact Nat.add_le_add first.2 tail.2

theorem safe (dataWidth : Nat) (destination : Bool) (state : State dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (control : WordHashCommonBackendControlState.Rep state.current.control physical)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth state)) :
    Safe (code dataWidth destination) state := by
  have first:=WordHashCommonBackendCounterOps.instruction_refines dataWidth (.packet true .nodeTag) (headCounter destination)
    state.current.control physical control cache
  refine ⟨WordHashCommonBackendCPUContextCounterCode.instruction_safe dataWidth (.packet true .nodeTag) (headCounter destination) state cache,?_⟩
  rw [(WordHashCommonBackendCPUContextCounterCode.instruction_effect_cost dataWidth (.packet true .nodeTag) (headCounter destination) state).1]
  exact WordHashCommonBackendCPUContextCounterCode.instruction_safe dataWidth (.packet true .fuel) (liveCounter destination) _ first.2.1

theorem owned (dataWidth : Nat) (destination : Bool) (state : State dataWidth) :
    (after dataWidth destination state).owned=state.owned := rfl

theorem depth (dataWidth : Nat) (destination : Bool) (state : State dataWidth) :
    (after dataWidth destination state).current.control.bank.depth=state.current.control.bank.depth :=
  (WordHashCommonBackendCounterResult.profile_preserves dataWidth destination state.current.control).1

end DynamicLexBFS.WordHashCommonBackendCPUCounterResultCode
