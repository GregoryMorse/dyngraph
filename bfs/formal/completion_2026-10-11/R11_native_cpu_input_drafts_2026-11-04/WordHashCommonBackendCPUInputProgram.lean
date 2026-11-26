module
public import WordHashCommonBackendCPUInputLowering

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInputProgram
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Source Input)
open WordHashCommonBackendOwnedInput (Operand)
open WordHashCommonBackendCPUProgram (Program logical Safe)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInputLowering (instructionCode)

def code (dataWidth : Nat) (plan : Source→Operand) : List Source → Program dataWidth
  | [] => .skip
  | target::rest => .sequence (instructionCode dataWidth target (plan target)) (code dataWidth plan rest)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem effect_cost (dataWidth : Nat) (plan : Source→Operand) (sources : List Source) (state : State dataWidth) :
    (logical (code dataWidth plan sources) state).1=(WordHashCommonBackendOwnedInput.profile dataWidth plan sources state).1 ∧
      (logical (code dataWidth plan sources) state).2≤(WordHashCommonBackendOwnedInput.profile dataWidth plan sources state).2 := by
  induction sources generalizing state with
  | nil => exact ⟨rfl,Nat.le_refl 0⟩
  | cons target rest ih =>
    have first:=WordHashCommonBackendCPUInputLowering.instruction_effect_cost dataWidth target (plan target) state
    have tail:=ih (WordHashCommonBackendOwnedInput.instruction dataWidth target (plan target) state).1
    constructor
    · change (logical (code dataWidth plan rest) (logical (instructionCode dataWidth target (plan target)) state).1).1=_
      rw [first.1,tail.1]
      rfl
    · change (logical (instructionCode dataWidth target (plan target)) state).2+
        (logical (code dataWidth plan rest) (logical (instructionCode dataWidth target (plan target)) state).1).2≤_
      rw [first.1]
      exact Nat.add_le_add first.2 tail.2

theorem safe (dataWidth : Nat) (plan : Source→Operand) (sources : List Source) (state : State dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (control : WordHashCommonBackendControlState.Rep state.current.control physical)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth state)) (owned : OwnedRep state input) :
    Safe (code dataWidth plan sources) state := by
  induction sources generalizing state with
  | nil => trivial
  | cons target rest ih =>
    have first:=WordHashCommonBackendOwnedInput.instruction_refines dataWidth target (plan target) state input physical control cache owned
    refine ⟨WordHashCommonBackendCPUInputLowering.instruction_safe dataWidth target (plan target) state cache,?_⟩
    rw [(WordHashCommonBackendCPUInputLowering.instruction_effect_cost dataWidth target (plan target) state).1]
    exact ih _ first.1 first.2.1 first.2.2.1

end DynamicLexBFS.WordHashCommonBackendCPUInputProgram
