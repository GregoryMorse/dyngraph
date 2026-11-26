module
public import WordHashCommonBackendCPUOwnedCoreBody

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInitialInputCode
open WordHashCallerIngress (Source)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUProgram (Program logical Safe)
open WordHashCommonBackendCPUFields (backend)

def lift (dataWidth : Nat) (state : State dataWidth) (incoming : WordHashCommonBackendIngress.State dataWidth) : State dataWidth :=
  (WordHashCommonBackendOwnedCaller.withIngress dataWidth state (incoming,0)).1

def instruction (dataWidth : Nat) (source : Source) : Program dataWidth :=
  WordHashCommonBackendCPUInputLowering.instructionCode dataWidth source
    (.current (.register (WordHashCommonBackendIncomingBuild.location source)))

def code (dataWidth : Nat) : List Source→Program dataWidth
  | [] => .skip
  | source::rest => .sequence (instruction dataWidth source) (code dataWidth rest)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem instruction_identity (dataWidth : Nat) (source : Source) (state : State dataWidth) :
    WordHashCommonBackendOwnedInput.instruction dataWidth source
      (.current (.register (WordHashCommonBackendIncomingBuild.location source))) state=
      let actual:=WordHashCommonBackendIncomingBuild.instruction dataWidth source state.current.control.bank.bank
      (lift dataWidth state actual.1,actual.2) := rfl

theorem instruction_effect_cost (dataWidth : Nat) (source : Source) (state : State dataWidth) :
    (logical (instruction dataWidth source) state).1=
      lift dataWidth state (WordHashCommonBackendIncomingBuild.instruction dataWidth source state.current.control.bank.bank).1 ∧
      (logical (instruction dataWidth source) state).2≤
        (WordHashCommonBackendIncomingBuild.instruction dataWidth source state.current.control.bank.bank).2 := by
  have actual:=WordHashCommonBackendCPUInputLowering.instruction_effect_cost dataWidth source
    (.current (.register (WordHashCommonBackendIncomingBuild.location source))) state
  rw [instruction_identity] at actual
  exact actual

theorem effect_cost (dataWidth : Nat) (sources : List Source) (state : State dataWidth) :
    (logical (code dataWidth sources) state).1=
      lift dataWidth state (WordHashCommonBackendIncomingBuild.profile dataWidth sources state.current.control.bank.bank).1 ∧
      (logical (code dataWidth sources) state).2≤
        (WordHashCommonBackendIncomingBuild.profile dataWidth sources state.current.control.bank.bank).2 := by
  induction sources generalizing state with
  | nil => exact ⟨rfl,Nat.le_refl 0⟩
  | cons source rest ih =>
    have first:=instruction_effect_cost dataWidth source state
    have tail:=ih (lift dataWidth state (WordHashCommonBackendIncomingBuild.instruction dataWidth source state.current.control.bank.bank).1)
    constructor
    · change (logical (code dataWidth rest) (logical (instruction dataWidth source) state).1).1=_
      rw [first.1,tail.1]
      rfl
    · change (logical (instruction dataWidth source) state).2+
        (logical (code dataWidth rest) (logical (instruction dataWidth source) state).1).2≤_
      rw [first.1]
      exact Nat.add_le_add first.2 tail.2

theorem safe (dataWidth : Nat) (sources : List Source) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth state) physical)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth state)) : Safe (code dataWidth sources) state := by
  induction sources generalizing state with
  | nil => trivial
  | cons source rest ih =>
    have first:=WordHashCommonBackendIncomingBuild.instruction_refines dataWidth source state.current.control.bank.bank physical core cache
    refine ⟨WordHashCommonBackendCPUInputLowering.instruction_safe dataWidth source
      (.current (.register (WordHashCommonBackendIncomingBuild.location source))) state cache,?_⟩
    rw [(instruction_effect_cost dataWidth source state).1]
    exact ih _ first.1 first.2.1

end DynamicLexBFS.WordHashCommonBackendCPUInitialInputCode
