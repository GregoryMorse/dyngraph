module
public import WordHashCommonBackendCPUCore
public import WordHashCommonBackendOwnedStepEnter

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedArguments
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedArguments (Arguments plan input)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendOwnedInput.profile

def run (dataWidth : Nat) (args : Arguments dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUInputRuntime.run dataWidth (plan args) WordHashCommonBackendIngress.sources state valid

def charge (dataWidth : Nat) (args : Arguments dataWidth) (state : Live dataWidth) : Nat :=
  (WordHashCommonBackendCPUInputRuntime.profile dataWidth (plan args) WordHashCommonBackendIngress.sources state).2

theorem correct_cost (dataWidth : Nat) (args : Arguments dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (saved : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view saved) :
    Result dataWidth (run dataWidth args state valid) saved physical ∧
      WordHashCommonBackendCPUIngress.InputRep dataWidth (run dataWidth args state valid).val (input args physical.core.store.heap) ∧
      charge dataWidth args state≤1392 := by
  have actual:=WordHashCommonBackendCPUInputRuntime.profile_correct_cost dataWidth (plan args) WordHashCommonBackendIngress.sources
    state view saved physical bank control cache owned
  rw [WordHashCommonBackendCPUInputRuntime.erasure] at actual
  have specification:=WordHashCommonBackendOwnedArguments.prepare_correct_cost dataWidth args view saved physical control cache owned
  exact ⟨⟨(WordHashCommonBackendOwnedArguments.prepare dataWidth args view).1,actual.1,actual.2.1,actual.2.2.1,actual.2.2.2.1⟩,
    WordHashCommonBackendCPUIngress.input_to_memory dataWidth _ _ _ actual.1 specification.2.2.2.1,actual.2.2.2.2⟩

theorem incoming (dataWidth : Nat) (args : Arguments dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :
    WordHashCommonBackendCPUBankEntry.Incoming dataWidth (run dataWidth args state valid) := by
  obtain ⟨view,bank,cache,saved,physical,control,owned⟩:=valid
  exact ⟨input args physical.core.store.heap,
    (correct_cost dataWidth args state ⟨view,bank,cache,saved,physical,control,owned⟩ view saved physical bank control cache owned).2.1⟩

theorem valid_after (dataWidth : Nat) (args : Arguments dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (run dataWidth args state valid) := by
  obtain ⟨view,bank,cache,saved,physical,control,owned⟩:=valid
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ saved physical
    (correct_cost dataWidth args state ⟨view,bank,cache,saved,physical,control,owned⟩ view saved physical bank control cache owned).1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedArguments
