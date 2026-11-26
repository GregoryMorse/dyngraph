module
public import WordHashCommonBackendCPUCandidateView
public import WordHashCommonBackendOwnedCandidateResult

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCandidateResult
open WordHashLookupPacket (Word)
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
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUCandidateCompute.run WordHashCommonBackendCPUCandidateView.run

def computed (dataWidth : Nat) (bits raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUCandidateCompute.run dataWidth bits raw state valid

def run (dataWidth : Nat) (bits raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUCandidateView.run dataWidth (computed dataWidth bits raw state valid) (WordHashCommonBackendCPUCandidateCompute.valid_after dataWidth bits raw state valid)

def charge (dataWidth : Nat) (bits raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUCandidateCompute.charge dataWidth bits raw state valid+
    WordHashCommonBackendCPUCandidateView.charge dataWidth (computed dataWidth bits raw state valid) (WordHashCommonBackendCPUCandidateCompute.valid_after dataWidth bits raw state valid)

theorem correct_cost (dataWidth : Nat) (bits raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth bits raw state valid).1 input (WordHashCommonBackendOwnedCandidateResult.reference bits raw physical) ∧
      (run dataWidth bits raw state valid).2=WordHashInteriorCandidate.view (WordHashCommonBackendOwnedCandidateResult.reference bits raw physical).core.store ∧
      charge dataWidth bits raw state valid≤2199 := by
  have first:=WordHashCommonBackendCPUCandidateCompute.correct_cost dataWidth bits raw state valid view input physical bank control cache owned hword
  obtain ⟨middle,b,c,k,o⟩:=first.1
  have shown:=WordHashCommonBackendCPUCandidateView.correct_cost dataWidth (computed dataWidth bits raw state valid)
    (WordHashCommonBackendCPUCandidateCompute.valid_after dataWidth bits raw state valid) middle input
    (WordHashCommonBackendOwnedCandidateResult.reference bits raw physical) b c k o hword
  exact ⟨shown.1,shown.2.1,Nat.add_le_add first.2 shown.2.2⟩

theorem valid_after (dataWidth : Nat) (bits raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth bits raw state valid).1 :=
  WordHashCommonBackendCPUCandidateView.valid_after dataWidth (computed dataWidth bits raw state valid) (WordHashCommonBackendCPUCandidateCompute.valid_after dataWidth bits raw state valid)

end DynamicLexBFS.WordHashCommonBackendCPUCandidateResult
