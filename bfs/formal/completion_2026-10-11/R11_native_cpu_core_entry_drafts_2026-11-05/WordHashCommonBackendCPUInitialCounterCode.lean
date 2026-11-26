module
public import WordHashCommonBackendCPUInitialInputCode

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInitialCounterCode
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendControlState (Counter)
open WordHashCommonBackendCPUProgram (Program logical Safe)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUContextCounterCode (lift)

def instruction (dataWidth : Nat) (target : Counter) : Program dataWidth :=
  WordHashCommonBackendCPUContextCounterCode.instruction dataWidth (WordHashCommonBackendControlInit.location target) target

def code (dataWidth : Nat) : List Counter→Program dataWidth
  | [] => .skip
  | target::rest => .sequence (instruction dataWidth target) (code dataWidth rest)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem instruction_effect_cost (dataWidth : Nat) (target : Counter) (state : State dataWidth) :
    (logical (instruction dataWidth target) state).1=
      lift dataWidth state (WordHashCommonBackendControlInit.instruction dataWidth target state.current.control).1 ∧
      (logical (instruction dataWidth target) state).2≤(WordHashCommonBackendControlInit.instruction dataWidth target state.current.control).2 :=
  WordHashCommonBackendCPUContextCounterCode.instruction_effect_cost dataWidth (WordHashCommonBackendControlInit.location target) target state

theorem effect_cost (dataWidth : Nat) (targets : List Counter) (state : State dataWidth) :
    (logical (code dataWidth targets) state).1=lift dataWidth state (WordHashCommonBackendControlInit.profile dataWidth targets state.current.control).1 ∧
      (logical (code dataWidth targets) state).2≤(WordHashCommonBackendControlInit.profile dataWidth targets state.current.control).2 := by
  induction targets generalizing state with
  | nil => exact ⟨rfl,Nat.le_refl 0⟩
  | cons target rest ih =>
    have first:=instruction_effect_cost dataWidth target state
    have tail:=ih (lift dataWidth state (WordHashCommonBackendControlInit.instruction dataWidth target state.current.control).1)
    constructor
    · change (logical (code dataWidth rest) (logical (instruction dataWidth target) state).1).1=_
      rw [first.1,tail.1]
      rfl
    · change (logical (instruction dataWidth target) state).2+
        (logical (code dataWidth rest) (logical (instruction dataWidth target) state).1).2≤_
      rw [first.1]
      exact Nat.add_le_add first.2 tail.2

theorem safe (dataWidth : Nat) (targets : List Counter) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth state) physical)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth state)) : Safe (code dataWidth targets) state := by
  induction targets generalizing state with
  | nil => trivial
  | cons target rest ih =>
    have first:=WordHashCommonBackendControlInit.instruction_refines dataWidth target state.current.control physical core cache
    refine ⟨WordHashCommonBackendCPUContextCounterCode.instruction_safe dataWidth (WordHashCommonBackendControlInit.location target) target state cache,?_⟩
    rw [(instruction_effect_cost dataWidth target state).1]
    exact ih _ first.1 first.2.1

end DynamicLexBFS.WordHashCommonBackendCPUInitialCounterCode
