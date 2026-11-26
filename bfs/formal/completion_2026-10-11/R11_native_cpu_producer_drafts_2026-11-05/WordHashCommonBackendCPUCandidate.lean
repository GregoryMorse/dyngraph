module
public import WordHashCommonBackendCPUCandidateResult
public import WordHashCommonBackendOwnedCandidate

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCandidate
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)
open WordHashCommonBackendOwnedCandidate (save_supported restore_supported)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUCoreList.run WordHashCommonBackendCPUCandidateResult.run WordHashCommonBackendCPUOptionStack.run

def saved (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :=
  WordHashCommonBackendCPUCoreList.run dataWidth base WordHashInteriorCandidate.saveCode save_supported state

def computed (dataWidth : Nat) (base bits raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUCandidateResult.run dataWidth bits raw (saved dataWidth base state)
    (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base WordHashInteriorCandidate.saveCode save_supported state valid)

def run (dataWidth : Nat) (base bits raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUOptionStack.run dataWidth base WordHashInteriorCandidate.restoreCode restore_supported (computed dataWidth base bits raw state valid)

def charge (dataWidth : Nat) (base bits raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Nat :=
  (WordHashCommonBackendCPUResume.listProfile dataWidth base WordHashInteriorCandidate.saveCode save_supported state).2+
    WordHashCommonBackendCPUCandidateResult.charge dataWidth bits raw (saved dataWidth base state)
      (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base WordHashInteriorCandidate.saveCode save_supported state valid)+
    WordHashCommonBackendCPUOptionStack.charge dataWidth base WordHashInteriorCandidate.restoreCode restore_supported (computed dataWidth base bits raw state valid)

def bound : Nat := 448*WordHashInteriorCandidate.saveCode.length+2199+448*WordHashInteriorCandidate.restoreCode.length

theorem correct_cost (dataWidth : Nat) (base bits raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth base bits raw state valid).1 input (WordHashCommonBackendOwnedCandidate.reference base bits raw physical).1 ∧
      (run dataWidth base bits raw state valid).2=(WordHashCommonBackendOwnedCandidate.reference base bits raw physical).2 ∧ charge dataWidth base bits raw state valid≤bound := by
  have save:=WordHashCommonBackendCPUOwnedStack.correct_cost dataWidth base WordHashInteriorCandidate.saveCode save_supported state view input physical bank control cache owned
  obtain ⟨first,b,c,k,o⟩:=save.1
  have compute:=WordHashCommonBackendCPUCandidateResult.correct_cost dataWidth bits raw (saved dataWidth base state)
    (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base WordHashInteriorCandidate.saveCode save_supported state valid)
    first input (WordHashCommonBackendOwnedCandidate.saved base physical) b c k o hword
  obtain ⟨second,sb,sc,sk,so⟩:=compute.1
  have restore:=WordHashCommonBackendCPUOptionStack.correct_cost dataWidth base WordHashInteriorCandidate.restoreCode restore_supported (computed dataWidth base bits raw state valid)
    second input (WordHashCommonBackendOwnedCandidate.computed base bits raw physical) sb sc sk so
  exact ⟨restore.1,restore.2.1.trans compute.2.1,Nat.add_le_add (Nat.add_le_add save.2 compute.2.2) restore.2.2⟩

theorem valid_after (dataWidth : Nat) (base bits raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth base bits raw state valid).1 :=
  WordHashCommonBackendCPUOptionStack.valid_after dataWidth base WordHashInteriorCandidate.restoreCode restore_supported (computed dataWidth base bits raw state valid)
    (WordHashCommonBackendCPUCandidateResult.valid_after dataWidth bits raw (saved dataWidth base state)
      (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base WordHashInteriorCandidate.saveCode save_supported state valid))

end DynamicLexBFS.WordHashCommonBackendCPUCandidate
