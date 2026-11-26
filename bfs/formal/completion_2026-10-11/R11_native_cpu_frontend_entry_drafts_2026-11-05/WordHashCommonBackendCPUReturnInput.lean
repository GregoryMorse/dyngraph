module
public import WordHashCommonBackendCPUProtectedCore
public import WordHashCommonBackendOwnedReturnInput

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUReturnInput
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)
open WordHashCommonBackendOwnedReturnInput (plan input)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendOwnedInput.profile

def run (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUInputRuntime.run dataWidth plan WordHashCommonBackendIngress.sources state valid

def charge (dataWidth : Nat) (state : Live dataWidth) : Nat :=
  (WordHashCommonBackendCPUInputRuntime.profile dataWidth plan WordHashCommonBackendIngress.sources state).2

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (saved : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view saved) :
    Result dataWidth (run dataWidth state valid) saved physical ∧
      WordHashCommonBackendCPUIngress.InputRep dataWidth (run dataWidth state valid).val (input saved physical) ∧ charge dataWidth state≤1392 := by
  have actual:=WordHashCommonBackendCPUInputRuntime.profile_correct_cost dataWidth plan WordHashCommonBackendIngress.sources
    state view saved physical bank control cache owned
  rw [WordHashCommonBackendCPUInputRuntime.erasure] at actual
  have specification:=WordHashCommonBackendOwnedReturnInput.prepare_correct_cost dataWidth view saved physical control cache owned
  exact ⟨⟨(WordHashCommonBackendOwnedReturnInput.prepare dataWidth view).1,actual.1,actual.2.1,actual.2.2.1,actual.2.2.2.1⟩,
    WordHashCommonBackendCPUIngress.input_to_memory dataWidth _ _ _ actual.1 specification.2.2.2.1,actual.2.2.2.2⟩

theorem incoming (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) :
    WordHashCommonBackendCPUBankEntry.Incoming dataWidth (run dataWidth state valid) := by
  obtain ⟨view,bank,cache,saved,physical,control,owned⟩:=valid
  exact ⟨input saved physical,(correct_cost dataWidth state ⟨view,bank,cache,saved,physical,control,owned⟩ view saved physical bank control cache owned).2.1⟩

theorem valid_after (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth state valid) := by
  obtain ⟨view,bank,cache,saved,physical,control,owned⟩:=valid
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ saved physical
    (correct_cost dataWidth state ⟨view,bank,cache,saved,physical,control,owned⟩ view saved physical bank control cache owned).1

end DynamicLexBFS.WordHashCommonBackendCPUReturnInput
