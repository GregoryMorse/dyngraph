module
public import WordHashCommonBackendCPUTargetChoice
public import WordHashCommonBackendOwnedPreparationLoad

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUPreparationLoad
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedPreparationLoad (code reference)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (destination requested limit : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUPreparationCode.run dataWidth destination requested limit code state valid
def charge (dataWidth : Nat) (destination requested limit : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUPreparationCode.charge dataWidth destination requested limit code state valid

theorem correct_cost (dataWidth : Nat) (destination requested limit : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth destination requested limit state valid) input (reference destination requested limit physical) ∧
      charge dataWidth destination requested limit state valid≤576 := WordHashCommonBackendCPUPreparationCode.correct_cost dataWidth destination requested limit code state valid view input physical bank control cache owned hword

theorem valid_after (dataWidth : Nat) (destination requested limit : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth destination requested limit state valid) :=
  WordHashCommonBackendCPUPreparationCode.valid_after dataWidth destination requested limit code state valid

end DynamicLexBFS.WordHashCommonBackendCPUPreparationLoad
