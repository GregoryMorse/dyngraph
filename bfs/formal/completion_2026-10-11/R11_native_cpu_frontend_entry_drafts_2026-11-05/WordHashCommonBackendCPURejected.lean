module
public import WordHashCommonBackendCPUAccepted
public import WordHashCommonBackendOwnedRejected

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPURejected
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedCoreSpec (Spec)

def run (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth × Bool :=
  (WordHashCommonBackendCPURawCaptured.run dataWidth .restore state valid,false)

def charge (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Nat := WordHashCommonBackendCPURawCaptured.charge dataWidth .restore state valid

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (saved : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view saved) :
    Spec dataWidth (run dataWidth state valid) (WordHashCommonBackendOwnedRejected.reference physical)
      (WordHashCommonBackendOwnedRejected.outputInput physical) ∧ charge dataWidth state valid≤WordHashCommonROMNativeCall.allowance+1679 := by
  have restored:=WordHashCommonBackendCPURawCaptured.correct_cost dataWidth .restore state valid view saved physical bank control cache owned
  exact ⟨WordHashCommonBackendCPUOwnedCoreSpec.of_result dataWidth _ _ _ _ restored.1 rfl
    (WordHashCommonBackendOwnedRawCaller.output_frame dataWidth .restore physical) (WordHashCommonBackendOwnedRawCaller.output_heap dataWidth .restore physical) rfl,restored.2⟩

theorem valid_after (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth state valid).1 :=
  WordHashCommonBackendCPURawCaptured.valid_after dataWidth .restore state valid

end DynamicLexBFS.WordHashCommonBackendCPURejected
