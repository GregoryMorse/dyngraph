module
public import WordHashCommonBackendCPUCandidateGuard
public import WordHashCommonBackendOwnedCandidateCompute

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCandidateCompute
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)
open WordHashCommonBackendOwnedCandidateCompute (loaded reference)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUCandidateCode.run WordHashCommonBackendCPUCandidateGuard.run reference

def prepared (dataWidth : Nat) (bits raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUCandidateCode.run dataWidth bits raw WordHashInteriorCandidate.inputCode state valid

def checked (dataWidth : Nat) (bits raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUCandidateGuard.run dataWidth (prepared dataWidth bits raw state valid)

theorem checked_valid (dataWidth : Nat) (bits raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (checked dataWidth bits raw state valid).1 := WordHashCommonBackendCPUCandidateGuard.valid_after dataWidth
      (prepared dataWidth bits raw state valid) (WordHashCommonBackendCPUCandidateCode.valid_after dataWidth bits raw WordHashInteriorCandidate.inputCode state valid)

def run (dataWidth : Nat) (bits raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  if (checked dataWidth bits raw state valid).2 then
    WordHashCommonBackendCPUCandidateCode.run dataWidth bits raw WordHashInteriorCandidate.bodyCode (checked dataWidth bits raw state valid).1 (checked_valid dataWidth bits raw state valid)
  else (checked dataWidth bits raw state valid).1

def charge (dataWidth : Nat) (bits raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Nat :=
  WordHashCommonBackendCPUCandidateCode.charge dataWidth bits raw WordHashInteriorCandidate.inputCode state valid+
    WordHashCommonBackendCPUCandidateGuard.charge dataWidth (prepared dataWidth bits raw state valid)+
    (if (checked dataWidth bits raw state valid).2 then
      WordHashCommonBackendCPUCandidateCode.charge dataWidth bits raw WordHashInteriorCandidate.bodyCode (checked dataWidth bits raw state valid).1 (checked_valid dataWidth bits raw state valid) else 0)

theorem correct_cost (dataWidth : Nat) (bits raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth bits raw state valid) input (reference bits raw physical) ∧ charge dataWidth bits raw state valid≤1962 := by
  have first:=WordHashCommonBackendCPUCandidateCode.correct_cost dataWidth bits raw WordHashInteriorCandidate.inputCode state valid view input physical bank control cache owned hword
  obtain ⟨middle,b,c,k,o⟩:=first.1
  have test:=WordHashCommonBackendCPUCandidateGuard.correct_cost dataWidth (prepared dataWidth bits raw state valid) middle input (loaded bits raw physical) b c k o
  obtain ⟨following,fb,fc,fk,fo⟩:=test.1
  have body:=WordHashCommonBackendCPUCandidateCode.correct_cost dataWidth bits raw WordHashInteriorCandidate.bodyCode (checked dataWidth bits raw state valid).1
    (checked_valid dataWidth bits raw state valid) following input (loaded bits raw physical) fb fc fk fo hword
  have a:=first.2
  have bnd:=body.2
  rw [WordHashCommonBackendOwnedCandidateCompute.code_lengths.1] at a
  rw [WordHashCommonBackendOwnedCandidateCompute.code_lengths.2] at bnd
  have chosen : (checked dataWidth bits raw state valid).2=WordHashInteriorCandidate.valid (loaded bits raw physical).core.store := test.2.1
  have scalar (a b c : Nat) (ha : a≤192*3) (hb : b≤234) (hc : c≤192*6) : a+b+c≤1962 := by as_aux_lemma => omega
  cases flag : (checked dataWidth bits raw state valid).2 with
  | false =>
    have expected : reference bits raw physical=loaded bits raw physical := by
      rw [WordHashCommonBackendOwnedCandidateCompute.reference_cases,←chosen,flag]
      rfl
    rw [expected]
    simp only [run,charge,flag,Bool.false_eq_true,ite_false,Nat.add_zero]
    exact ⟨test.1,Nat.le_trans (Nat.add_le_add a test.2.2) (by decide)⟩
  | true =>
    have expected : reference bits raw physical=WordHashCommonBackendOwnedCandidateCode.reference bits raw WordHashInteriorCandidate.bodyCode (loaded bits raw physical) := by
      rw [WordHashCommonBackendOwnedCandidateCompute.reference_cases,←chosen,flag]
      rfl
    rw [expected]
    simp only [run,charge,flag,ite_true]
    exact ⟨body.1,scalar _ _ _ a test.2.2 bnd⟩

theorem valid_after (dataWidth : Nat) (bits raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth bits raw state valid) := by
  unfold run
  split
  · exact WordHashCommonBackendCPUCandidateCode.valid_after dataWidth bits raw WordHashInteriorCandidate.bodyCode
      (checked dataWidth bits raw state valid).1 (checked_valid dataWidth bits raw state valid)
  · exact checked_valid dataWidth bits raw state valid

end DynamicLexBFS.WordHashCommonBackendCPUCandidateCompute
