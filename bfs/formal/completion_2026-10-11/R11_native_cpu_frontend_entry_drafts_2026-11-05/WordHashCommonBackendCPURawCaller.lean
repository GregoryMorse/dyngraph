module
public import WordHashCommonBackendCPUStepEnter
public import WordHashCommonBackendOwnedRawCaller

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPURawCaller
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
  WordHashCommonROMNativeCall.allowance

def run (dataWidth : Nat) (entry : Caller) (state : Live dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller entry) state

def charge (dataWidth : Nat) (entry : Caller) (state : Live dataWidth) : Nat :=
  (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.caller entry))) state.val).2

theorem correct_cost (dataWidth : Nat) (entry : Caller) (state : Live dataWidth) (view : State dataWidth) (saved : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (control : WordHashCommonBackendControlState.Rep view.current.control physical) (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view saved) :
    Result dataWidth (run dataWidth entry state) saved (WordHashCommonBackendOwnedRawCaller.reference entry physical) ∧
      charge dataWidth entry state≤WordHashCommonROMNativeCall.allowance+55 := by
  obtain ⟨following,b,c,k,s,cost⟩:=WordHashCommonBackendCPUFrameLeaves.callback_correct_cost dataWidth (.caller entry) state view physical.core bank control.1 cache
  rw [WordHashCommonBackendCPUCoreCallback.caller_result] at c
  exact ⟨WordHashCommonBackendCPUOwnedFrames.lift dataWidth _ view following saved physical _ control owned b c k s,cost⟩

theorem valid_after (dataWidth : Nat) (entry : Caller) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth entry state) := by
  obtain ⟨view,bank,cache,saved,physical,control,owned⟩:=valid
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ saved _
    (correct_cost dataWidth entry state view saved physical bank control cache owned).1

end DynamicLexBFS.WordHashCommonBackendCPURawCaller
