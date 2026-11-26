module
public import WordHashCommonBackendCPUComputedGuard
public import WordHashCommonBackendOwnedPreparationCode

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUPreparationCode
open WordHashLookupPacket (Word)
open WordHashInteriorPreparation (Instruction)
open WordHashCommonBackendOwnedPreparationCode (instruction)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (destination requested limit : Word dataWidth) (code : List Instruction) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUArithmeticList.run dataWidth (code.map (instruction destination requested limit)) state valid

def charge (dataWidth : Nat) (destination requested limit : Word dataWidth) (code : List Instruction) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUArithmeticList.charge dataWidth (code.map (instruction destination requested limit)) state valid

theorem correct_cost (dataWidth : Nat) (destination requested limit : Word dataWidth) (code : List Instruction)
    (state : Live dataWidth) (valid : Valid dataWidth state) (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth destination requested limit code state valid) input (WordHashCommonBackendOwnedPreparationCode.reference destination requested limit code physical) ∧
      charge dataWidth destination requested limit code state valid≤192*code.length := by
  have result:=WordHashCommonBackendCPUArithmeticList.correct_cost dataWidth (code.map (instruction destination requested limit)) state valid view input physical bank control cache owned
  rw [WordHashCommonBackendOwnedPreparationCode.list_reference dataWidth destination requested limit code physical hword,List.length_map] at result
  exact result

theorem valid_after (dataWidth : Nat) (destination requested limit : Word dataWidth) (code : List Instruction) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (run dataWidth destination requested limit code state valid) := WordHashCommonBackendCPUArithmeticList.valid_after dataWidth (code.map (instruction destination requested limit)) state valid

end DynamicLexBFS.WordHashCommonBackendCPUPreparationCode
