module
public import WordHashCommonBackendCPUOwnedRecordCapture
public import WordHashCommonBackendOwnedDualSuccess

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedDualSuccess
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedDualSuccess (retainedKey recorded)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUOwnedControlErase.run dataWidth base false retainedKey
    (WordHashCommonBackendCPUCounterResult.run dataWidth true state valid)
    (WordHashCommonBackendCPUCounterResult.valid_after dataWidth true state valid) hword

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  (run dataWidth base state valid hword,(WordHashCommonBackendCPUCounterResult.profile dataWidth true state).2+
    (WordHashCommonBackendCPUOwnedControlErase.profile dataWidth base false retainedKey
      (WordHashCommonBackendCPUCounterResult.run dataWidth true state valid)
      (WordHashCommonBackendCPUCounterResult.valid_after dataWidth true state valid) hword).2)

def bound (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  96+WordHashCommonBackendCPUOwnedControlErase.bound dataWidth base false retainedKey input (recorded physical)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPULookupLoop.factor WordHashCommonBackendCPUOwnedProtectedUnlink.visits

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth base state valid hword) (WordHashCommonBackendOwnedDualSuccess.outputInput base input physical)
      (WordHashCommonBackendOwnedDualSuccess.reference base input physical) ∧ (profile dataWidth base state valid hword).2≤bound dataWidth base input physical := by
  have counted:=WordHashCommonBackendCPUCounterResult.correct_cost dataWidth true state valid view input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=counted.1
  have erased:=WordHashCommonBackendCPUOwnedControlErase.correct_cost dataWidth base false retainedKey
    (WordHashCommonBackendCPUCounterResult.run dataWidth true state valid) (WordHashCommonBackendCPUCounterResult.valid_after dataWidth true state valid)
    hword middle input (recorded physical) b c k o
  exact ⟨erased.1,Nat.add_le_add counted.2 erased.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base state valid hword) := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth base state ⟨view,bank,cache,input,physical,control,owned⟩ hword view input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedDualSuccess
