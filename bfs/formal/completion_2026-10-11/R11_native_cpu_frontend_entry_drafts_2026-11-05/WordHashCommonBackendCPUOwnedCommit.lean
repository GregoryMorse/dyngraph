module
public import WordHashCommonBackendCPUReturn
public import WordHashCommonBackendOwnedCommit

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedCommit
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
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUReturn.run WordHashCommonBackendCPURawCaptured.run

def returned (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth := WordHashCommonBackendCPUReturn.run dataWidth state valid

def run (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPURawCaptured.run dataWidth .commit (returned dataWidth state valid) (WordHashCommonBackendCPUReturn.valid_after dataWidth state valid)

def charge (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Nat :=
  WordHashCommonBackendCPUReturn.charge dataWidth state valid+
    WordHashCommonBackendCPURawCaptured.charge dataWidth .commit (returned dataWidth state valid) (WordHashCommonBackendCPUReturn.valid_after dataWidth state valid)

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) (view : State dataWidth) (saved : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (control : WordHashCommonBackendControlState.Rep view.current.control physical) (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view saved) :
    Result dataWidth (run dataWidth state valid) (WordHashCommonBackendOwnedCommit.outputInput saved physical)
      (WordHashCommonBackendOwnedCommit.reference saved physical) ∧ charge dataWidth state valid≤WordHashCommonROMNativeCall.allowance+3476 := by
  have returning:=WordHashCommonBackendCPUReturn.correct_cost dataWidth state valid view saved physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=returning.1
  have committed:=WordHashCommonBackendCPURawCaptured.correct_cost dataWidth .commit (returned dataWidth state valid)
    (WordHashCommonBackendCPUReturn.valid_after dataWidth state valid) middle saved (WordHashCommonBackendOwnedReturn.reference saved physical) b c k o
  have scalar (a b allowance : Nat) (ha : a≤1797) (hb : b≤allowance+1679) : a+b≤allowance+3476 := by as_aux_lemma => omega
  exact ⟨committed.1,scalar _ _ _ returning.2 committed.2⟩

theorem valid_after (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth state valid) :=
  WordHashCommonBackendCPURawCaptured.valid_after dataWidth .commit (returned dataWidth state valid) (WordHashCommonBackendCPUReturn.valid_after dataWidth state valid)

end DynamicLexBFS.WordHashCommonBackendCPUOwnedCommit
