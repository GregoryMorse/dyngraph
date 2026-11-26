module
public import WordHashCommonBackendCPUOwnedDual
public import WordHashCommonBackendOwnedCapturedDual

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedCapturedDual
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Bool :=
  WordHashCommonBackendCPUOwnedDual.run dataWidth base (WordHashCommonBackendCPUOwnedRecordCapture.run dataWidth state valid)
    (WordHashCommonBackendCPUOwnedRecordCapture.valid_after dataWidth state valid) hword

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : (Live dataWidth × Bool) × Nat :=
  (run dataWidth base state valid hword,(WordHashCommonBackendCPUOwnedRecordCapture.profile dataWidth state valid).2+
    (WordHashCommonBackendCPUOwnedDual.profile dataWidth base (WordHashCommonBackendCPUOwnedRecordCapture.run dataWidth state valid)
      (WordHashCommonBackendCPUOwnedRecordCapture.valid_after dataWidth state valid) hword).2)

def bound (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  96+WordHashCommonBackendCPUOwnedDual.bound dataWidth base (WordHashCommonBackendOwnedRecordCapture.outputInput input physical) physical

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPULookupLoop.factor WordHashCommonBackendCPUOwnedProtectedUnlink.visits

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    let expected:=WordHashPhysicalControl.dual base.val input.limit input.frame input.packet
      (physical.core.store.registers (.packet false .key)) (physical.core.store.registers (.packet false .value)) physical
    Result dataWidth (run dataWidth base state valid hword).1 (WordHashCommonBackendOwnedCapturedDual.outputInput base input physical) expected.state ∧
      (run dataWidth base state valid hword).2=expected.accepted ∧ (profile dataWidth base state valid hword).2≤bound dataWidth base input physical := by
  have captured:=WordHashCommonBackendCPUOwnedRecordCapture.correct_cost dataWidth state valid view input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=captured.1
  have called:=WordHashCommonBackendCPUOwnedDual.correct_cost dataWidth base (WordHashCommonBackendCPUOwnedRecordCapture.run dataWidth state valid)
    (WordHashCommonBackendCPUOwnedRecordCapture.valid_after dataWidth state valid) hword
    middle (WordHashCommonBackendOwnedRecordCapture.outputInput input physical) physical b c k o
  exact ⟨called.1,called.2.1,Nat.add_le_add captured.2 called.2.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base state valid hword).1 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth base state ⟨view,bank,cache,input,physical,control,owned⟩ hword view input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedCapturedDual
