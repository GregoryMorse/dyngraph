module
public import WordHashCommonBackendCPUReturnInput
public import WordHashCommonBackendOwnedReturn

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUReturn
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUReturnInput.run WordHashCommonBackendCPUOwnedIngress.run

def prepared (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth := WordHashCommonBackendCPUReturnInput.run dataWidth state valid

def run (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUOwnedIngress.run dataWidth WordHashCallerIngress.returnProgram (prepared dataWidth state valid)
    (WordHashCommonBackendCPUReturnInput.incoming dataWidth state valid)

def charge (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Nat :=
  WordHashCommonBackendCPUReturnInput.charge dataWidth state+
    WordHashCommonBackendCPUOwnedIngress.charge dataWidth WordHashCallerIngress.returnProgram (prepared dataWidth state valid)

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) (view : State dataWidth) (saved : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (control : WordHashCommonBackendControlState.Rep view.current.control physical) (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view saved) :
    Result dataWidth (run dataWidth state valid) saved (WordHashCommonBackendOwnedReturn.reference saved physical) ∧ charge dataWidth state valid≤1797 := by
  have preparation:=WordHashCommonBackendCPUReturnInput.correct_cost dataWidth state valid view saved physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=preparation.1
  have returned:=WordHashCommonBackendCPUOwnedIngress.correct_cost dataWidth WordHashCallerIngress.returnProgram (prepared dataWidth state valid)
    (WordHashCommonBackendCPUReturnInput.incoming dataWidth state valid) middle saved
    (WordHashCommonBackendOwnedReturnInput.input saved physical) physical b c k o preparation.2.1
  have last:=returned.2
  rw [WordHashReturnFrameSource.return_length] at last
  have scalar (a b : Nat) (ha : a≤1392) (hb : b≤27*15) : a+b≤1797 := by as_aux_lemma => omega
  exact ⟨returned.1,scalar _ _ preparation.2.2 last⟩

theorem valid_after (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth state valid) :=
  WordHashCommonBackendCPUOwnedIngress.valid_after dataWidth WordHashCallerIngress.returnProgram (prepared dataWidth state valid)
    (WordHashCommonBackendCPUReturnInput.incoming dataWidth state valid) (WordHashCommonBackendCPUReturnInput.valid_after dataWidth state valid)

end DynamicLexBFS.WordHashCommonBackendCPUReturn
