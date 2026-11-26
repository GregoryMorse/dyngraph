module
public import WordHashCommonBackendCPUSelector
public import WordHashCommonBackendOwnedCandidateCode

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCandidateCode
open WordHashLookupPacket (Word)
open WordHashInteriorCandidate (Instruction)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)
open WordHashCommonBackendOwnedCandidateCode (instruction)

def run (dataWidth : Nat) (bits raw : Word dataWidth) (code : List Instruction) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUArithmeticList.run dataWidth (code.map (instruction bits raw)) state valid

def charge (dataWidth : Nat) (bits raw : Word dataWidth) (code : List Instruction) (state : Live dataWidth) (valid : Valid dataWidth state) : Nat :=
  WordHashCommonBackendCPUArithmeticList.charge dataWidth (code.map (instruction bits raw)) state valid

theorem correct_cost (dataWidth : Nat) (bits raw : Word dataWidth) (code : List Instruction) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth bits raw code state valid) input (WordHashCommonBackendOwnedCandidateCode.reference bits raw code physical) ∧
      charge dataWidth bits raw code state valid≤192*code.length := by
  have result:=WordHashCommonBackendCPUArithmeticList.correct_cost dataWidth (code.map (instruction bits raw)) state valid view input physical bank control cache owned
  rw [WordHashCommonBackendOwnedCandidateCode.list_reference dataWidth bits raw code physical hword,List.length_map] at result
  exact result

theorem valid_after (dataWidth : Nat) (bits raw : Word dataWidth) (code : List Instruction) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (run dataWidth bits raw code state valid) := WordHashCommonBackendCPUArithmeticList.valid_after dataWidth (code.map (instruction bits raw)) state valid

end DynamicLexBFS.WordHashCommonBackendCPUCandidateCode
