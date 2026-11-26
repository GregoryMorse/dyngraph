module
public import WordHashCommonBackendCPUOwnedControlPut
public import WordHashCommonBackendOwnedDualGuard

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedDualGuard
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth × Bool :=
  WordHashCommonBackendCPUPairGuard.run dataWidth (.register (.packet true .answerTag)) (.literal 0) .equal state

def charge (dataWidth : Nat) (state : Live dataWidth) : Nat :=
  WordHashCommonBackendCPUPairGuard.charge dataWidth (.register (.packet true .answerTag)) (.literal 0) .equal state

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (view : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (control : WordHashCommonBackendControlState.Rep view.current.control physical) (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth state).1 input physical ∧ (run dataWidth state).2=WordHashCommonBackendOwnedDualGuard.missing physical ∧ charge dataWidth state≤117 := by
  obtain ⟨following,b,c,k,s,flag,cost⟩:=WordHashCommonBackendCPUPutMutationFrame.pair_correct_cost dataWidth
    (.register (.packet true .answerTag)) (.literal 0) .equal state view physical.core bank control.1 cache
  have meaning : (fun target : WordHashPhysicalControl.State dataWidth=>WordHashCommonBackendGuard.reference .equal
      (WordHashCommonBackendPairGuard.meaning (.register (.packet true .answerTag)) target.core)
      (WordHashCommonBackendPairGuard.meaning (.literal 0) target.core))=WordHashCommonBackendOwnedDualGuard.missing := by
    as_aux_lemma => rfl
  rw [congrFun meaning physical] at flag
  have result:=WordHashCommonBackendCPUOwnedFrames.lift dataWidth (run dataWidth state).1 view following input physical physical.core control owned b c k s
  exact ⟨result,flag,cost⟩

theorem valid_after (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth state).1 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth state view input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input physical actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedDualGuard
