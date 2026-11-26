module
public import WordHashCommonBackendCPUOwnedArgumentCapture
public import WordHashCommonBackendOwnedRecordCapture

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedRecordCapture
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedRecordCapture (keySource valueSource)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUOwnedArgumentCapture.run dataWidth .initialized valueSource
    (WordHashCommonBackendCPUOwnedArgumentCapture.run dataWidth .capacity keySource state valid)
    (WordHashCommonBackendCPUOwnedArgumentCapture.valid_after dataWidth .capacity keySource state valid)

def profile (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth × Nat :=
  (run dataWidth state valid,(WordHashCommonBackendCPUOwnedArgumentCapture.profile dataWidth .capacity keySource state).2+
    (WordHashCommonBackendCPUOwnedArgumentCapture.profile dataWidth .initialized valueSource
      (WordHashCommonBackendCPUOwnedArgumentCapture.run dataWidth .capacity keySource state valid)).2)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth state valid) (WordHashCommonBackendOwnedRecordCapture.outputInput input physical) physical ∧
      (profile dataWidth state valid).2≤96 := by
  have key:=WordHashCommonBackendCPUOwnedArgumentCapture.correct_cost dataWidth .capacity keySource state valid view input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=key.1
  have value:=WordHashCommonBackendCPUOwnedArgumentCapture.correct_cost dataWidth .initialized valueSource
    (WordHashCommonBackendCPUOwnedArgumentCapture.run dataWidth .capacity keySource state valid)
    (WordHashCommonBackendCPUOwnedArgumentCapture.valid_after dataWidth .capacity keySource state valid)
    middle (WordHashCommonBackendOwnedArgumentCapture.updated .capacity input (WordHashCommonBackendOwnedInput.meaning keySource input physical)) physical b c k o
  have sum:=Nat.add_le_add key.2 value.2
  exact ⟨value.1,sum⟩

theorem valid_after (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth state valid) := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth state ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ physical actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedRecordCapture
