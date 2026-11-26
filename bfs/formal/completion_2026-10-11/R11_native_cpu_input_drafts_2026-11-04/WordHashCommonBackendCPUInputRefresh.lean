module
public import WordHashCommonBackendCPUInputRuntime

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInputRefresh
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Source Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUInputRuntime.run dataWidth (WordHashCommonBackendOwnedInput.refreshPlan destination)
    WordHashCommonBackendIngress.sources state valid

def charge (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) : Nat :=
  (WordHashCommonBackendCPUInputRuntime.profile dataWidth (WordHashCommonBackendOwnedInput.refreshPlan destination)
    WordHashCommonBackendIngress.sources state).2

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendOwnedInput.profile

theorem correct_cost (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (valid : Valid dataWidth state)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth destination state valid) input physical ∧
      WordHashCommonBackendCPUIngress.InputRep dataWidth (run dataWidth destination state valid).val
        (WordHashCommonBackendOwnedInput.refreshInput destination input physical) ∧ charge dataWidth destination state≤1392 := by
  have actual:=WordHashCommonBackendCPUInputRuntime.profile_correct_cost dataWidth (WordHashCommonBackendOwnedInput.refreshPlan destination)
    WordHashCommonBackendIngress.sources state logical input physical bank control cache owned
  rw [WordHashCommonBackendCPUInputRuntime.erasure] at actual
  have specification:=WordHashCommonBackendOwnedInput.refresh_input_refines dataWidth destination logical input physical control cache owned
  refine ⟨⟨(WordHashCommonBackendOwnedInput.produce dataWidth (WordHashCommonBackendOwnedInput.refreshPlan destination) logical).1,
    actual.1,actual.2.1,actual.2.2.1,actual.2.2.2.1⟩,?_,?_⟩
  · exact WordHashCommonBackendCPUIngress.input_to_memory dataWidth _ _ _ actual.1 specification.2.2.2.1
  · exact actual.2.2.2.2

theorem valid_after (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (run dataWidth destination state valid) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input physical
    (correct_cost dataWidth destination state ⟨logical,bank,cache,input,physical,control,owned⟩ logical input physical bank control cache owned).1

end DynamicLexBFS.WordHashCommonBackendCPUInputRefresh
