module
public import WordHashCommonBackendCPUProducerPrefix
public import WordHashCommonBackendOwnedMarshal

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedMarshal
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedArguments (Arguments)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUOwnedArguments.run WordHashCommonBackendCPUOwnedIngress.run

def prepared (dataWidth : Nat) (args : Arguments dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUOwnedArguments.run dataWidth args state valid

def run (dataWidth : Nat) (args : Arguments dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUOwnedIngress.run dataWidth WordHashCallerIngress.program (prepared dataWidth args state valid)
    (WordHashCommonBackendCPUOwnedArguments.incoming dataWidth args state valid)

def charge (dataWidth : Nat) (args : Arguments dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Nat :=
  WordHashCommonBackendCPUOwnedArguments.charge dataWidth args state+
    WordHashCommonBackendCPUOwnedIngress.charge dataWidth WordHashCallerIngress.program (prepared dataWidth args state valid)

theorem correct_cost (dataWidth : Nat) (args : Arguments dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (saved : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view saved) :
    Result dataWidth (run dataWidth args state valid) saved (WordHashCommonBackendOwnedMarshal.reference args physical) ∧
      charge dataWidth args state valid≤3525 := by
  have preparation:=WordHashCommonBackendCPUOwnedArguments.correct_cost dataWidth args state valid view saved physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=preparation.1
  have entered:=WordHashCommonBackendCPUOwnedIngress.correct_cost dataWidth WordHashCallerIngress.program (prepared dataWidth args state valid)
    (WordHashCommonBackendCPUOwnedArguments.incoming dataWidth args state valid) middle saved
    (WordHashCommonBackendOwnedArguments.input args physical.core.store.heap) physical b c k o preparation.2.1
  have last:=entered.2
  rw [WordHashCallerIngress.program_length] at last
  have scalar (a b : Nat) (ha : a≤1392) (hb : b≤27*79) : a+b≤3525 := by as_aux_lemma => omega
  exact ⟨entered.1,scalar _ _ preparation.2.2 last⟩

theorem valid_after (dataWidth : Nat) (args : Arguments dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (run dataWidth args state valid) :=
  WordHashCommonBackendCPUOwnedIngress.valid_after dataWidth WordHashCallerIngress.program (prepared dataWidth args state valid)
    (WordHashCommonBackendCPUOwnedArguments.incoming dataWidth args state valid)
    (WordHashCommonBackendCPUOwnedArguments.valid_after dataWidth args state valid)

end DynamicLexBFS.WordHashCommonBackendCPUOwnedMarshal
