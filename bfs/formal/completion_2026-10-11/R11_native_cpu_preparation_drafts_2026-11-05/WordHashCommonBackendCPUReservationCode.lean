module
public import WordHashCommonBackendCPUPreparationLoad
public import WordHashCommonBackendOwnedReservationCode

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUReservationCode
open WordHashLookupPacket (word)
open WordHashCommonBackendOwnedReservationCode (code reference)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUPreparationDecision.run dataWidth (word dataWidth 0) (word dataWidth 0) (word dataWidth 0) code state valid
def charge (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUPreparationDecision.charge dataWidth (word dataWidth 0) (word dataWidth 0) (word dataWidth 0) code state valid
def bound : Nat := WordHashCommonBackendCPUPreparationDecision.bound code

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth state valid).1 input (reference physical).1 ∧ (run dataWidth state valid).2=(reference physical).2 ∧ charge dataWidth state valid≤bound := by
  have result:=WordHashCommonBackendCPUPreparationDecision.correct_cost dataWidth (word dataWidth 0) (word dataWidth 0) (word dataWidth 0) code state valid view input physical bank control cache owned hword
  rw [WordHashCommonBackendOwnedReservationCode.code_reference] at result
  exact result

theorem valid_after (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth state valid).1 :=
  WordHashCommonBackendCPUPreparationDecision.valid_after dataWidth (word dataWidth 0) (word dataWidth 0) (word dataWidth 0) code state valid

end DynamicLexBFS.WordHashCommonBackendCPUReservationCode
