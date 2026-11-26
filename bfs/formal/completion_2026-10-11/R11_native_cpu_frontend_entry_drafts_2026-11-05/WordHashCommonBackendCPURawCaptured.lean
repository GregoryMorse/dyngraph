module
public import WordHashCommonBackendCPURawCaller

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPURawCaptured
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonFamily (Caller)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPURawCaller.run WordHashCommonBackendCPUOwnedCapture.run

def run (dataWidth : Nat) (entry : Caller) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUOwnedCapture.run dataWidth (WordHashCommonBackendCPURawCaller.run dataWidth entry state)
    (WordHashCommonBackendCPURawCaller.valid_after dataWidth entry state valid)

def charge (dataWidth : Nat) (entry : Caller) (state : Live dataWidth) (valid : Valid dataWidth state) : Nat :=
  WordHashCommonBackendCPURawCaller.charge dataWidth entry state+
    (WordHashCommonBackendCPUOwnedCapture.profile dataWidth (WordHashCommonBackendCPURawCaller.run dataWidth entry state)
      (WordHashCommonBackendCPURawCaller.valid_after dataWidth entry state valid)).2

theorem correct_cost (dataWidth : Nat) (entry : Caller) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (saved : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view saved) :
    Result dataWidth (run dataWidth entry state valid) (WordHashCommonBackendOwnedRawCaller.outputInput entry physical)
      (WordHashCommonBackendOwnedRawCaller.reference entry physical) ∧ charge dataWidth entry state valid≤WordHashCommonROMNativeCall.allowance+1679 := by
  have called:=WordHashCommonBackendCPURawCaller.correct_cost dataWidth entry state view saved physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=called.1
  have captured:=WordHashCommonBackendCPUOwnedCapture.correct_cost dataWidth (WordHashCommonBackendCPURawCaller.run dataWidth entry state)
    (WordHashCommonBackendCPURawCaller.valid_after dataWidth entry state valid) middle saved
    (WordHashCommonBackendOwnedRawCaller.reference entry physical) b c k o
  have scalar (a b allowance : Nat) (ha : a≤allowance+55) (hb : b≤1624) : a+b≤allowance+1679 := by as_aux_lemma => omega
  exact ⟨captured.1,scalar _ _ _ called.2 captured.2⟩

theorem valid_after (dataWidth : Nat) (entry : Caller) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth entry state valid) :=
  WordHashCommonBackendCPUOwnedCapture.valid_after dataWidth (WordHashCommonBackendCPURawCaller.run dataWidth entry state)
    (WordHashCommonBackendCPURawCaller.valid_after dataWidth entry state valid)

end DynamicLexBFS.WordHashCommonBackendCPURawCaptured
