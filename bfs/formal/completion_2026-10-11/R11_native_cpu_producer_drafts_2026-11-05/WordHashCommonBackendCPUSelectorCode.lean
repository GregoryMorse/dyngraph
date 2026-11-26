module
public import WordHashCommonBackendCPUOptionStack
public import WordHashCommonBackendOwnedSelectorCode

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUSelectorCode
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)
open WordHashCommonBackendOwnedSelectorCode (code)

def run (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUDecision.run dataWidth code state valid
def charge (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUDecision.charge dataWidth code state valid
def bound : Nat := WordHashCommonBackendCPUDecision.bound code

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth state valid).1 input (WordHashCommonBackendOwnedSelectorCode.reference physical).1 ∧
      (run dataWidth state valid).2=(WordHashCommonBackendOwnedSelectorCode.reference physical).2 ∧ charge dataWidth state valid≤bound := by
  have result:=WordHashCommonBackendCPUDecision.correct_cost dataWidth code state valid view input physical bank control cache owned
  rw [WordHashCommonBackendOwnedSelectorCode.code_reference dataWidth physical hword] at result
  exact result

theorem valid_after (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth state valid).1 :=
  WordHashCommonBackendCPUDecision.valid_after dataWidth code state valid

end DynamicLexBFS.WordHashCommonBackendCPUSelectorCode
