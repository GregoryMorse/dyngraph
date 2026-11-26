module
public import WordHashCommonBackendCPUOwnedScheduledErase
public import WordHashCommonBackendCPUOwnedFinishDual

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedMigrating
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedMigrating (Edit changed changedInput)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)
open WordHashCommonBackendCPUOwnedCoreSpec (Spec)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPULookupLoop.factor WordHashCommonBackendCPUOwnedProtectedUnlink.visits
  WordHashCommonBackendCPUOwnedScheduledPut.run WordHashCommonBackendCPUOwnedScheduledPut.profile WordHashCommonBackendCPUOwnedScheduledPut.bound
  WordHashCommonBackendCPUOwnedScheduledErase.run WordHashCommonBackendCPUOwnedScheduledErase.profile WordHashCommonBackendCPUOwnedScheduledErase.bound
  WordHashCommonBackendCPUOwnedFinishDual.run WordHashCommonBackendCPUOwnedFinishDual.profile

def changedRun (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Bool :=
  match edit with
  | .put => WordHashCommonBackendCPUOwnedScheduledPut.run dataWidth base state valid hword
  | .erase => WordHashCommonBackendCPUOwnedScheduledErase.run dataWidth base state valid hword

def changedProfile (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : (Live dataWidth × Bool) × Nat :=
  match edit with
  | .put => WordHashCommonBackendCPUOwnedScheduledPut.profile dataWidth base state valid hword
  | .erase => WordHashCommonBackendCPUOwnedScheduledErase.profile dataWidth base state valid hword

def changedBound (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  match edit with
  | .put => WordHashCommonBackendCPUOwnedScheduledPut.bound dataWidth base input physical
  | .erase => WordHashCommonBackendCPUOwnedScheduledErase.bound dataWidth base input physical

theorem changed_correct_cost (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (changedRun dataWidth base edit state valid hword).1 (changedInput base edit input physical) (changed base edit input physical).state ∧
      (changedRun dataWidth base edit state valid hword).2=(changed base edit input physical).accepted ∧
      (changedProfile dataWidth base edit state valid hword).2≤changedBound dataWidth base edit input physical := by
  cases edit with
  | put => exact WordHashCommonBackendCPUOwnedScheduledPut.correct_cost dataWidth base state valid hword view input physical bank control cache owned
  | erase => exact WordHashCommonBackendCPUOwnedScheduledErase.correct_cost dataWidth base state valid hword view input physical bank control cache owned

theorem changed_valid (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (changedRun dataWidth base edit state valid hword).1 := by
  cases edit with
  | put => exact WordHashCommonBackendCPUOwnedScheduledPut.valid_after dataWidth base state valid hword
  | erase => exact WordHashCommonBackendCPUOwnedScheduledErase.valid_after dataWidth base state valid hword

def run (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Bool :=
  WordHashCommonBackendCPUFlow.append (WordHashCommonBackendCPUOwnedFinishDual.run dataWidth)
    (changedRun dataWidth base edit state valid hword) (changed_valid dataWidth base edit state valid hword)

def profile (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : (Live dataWidth × Bool) × Nat :=
  (run dataWidth base edit state valid hword,WordHashCommonBackendCPUFlow.appendCost
    (fun state valid=>(WordHashCommonBackendCPUOwnedFinishDual.profile dataWidth state valid).2)
    (changedRun dataWidth base edit state valid hword) (changed_valid dataWidth base edit state valid hword)
    (changedProfile dataWidth base edit state valid hword).2)

def bound (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  changedBound dataWidth base edit input physical+(2*WordHashCommonROMNativeCall.allowance+7168)

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Spec dataWidth (run dataWidth base edit state valid hword) (WordHashCommonBackendOwnedMigrating.reference base edit input physical)
      (WordHashCommonBackendOwnedMigrating.outputInput base edit input physical) ∧
      (profile dataWidth base edit state valid hword).2≤bound dataWidth base edit input physical := by
  have before:=changed_correct_cost dataWidth base edit state valid hword view input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=before.1
  have finished:=WordHashCommonBackendCPUOwnedFinishDual.correct_cost dataWidth (changedRun dataWidth base edit state valid hword).1
    (changed_valid dataWidth base edit state valid hword) middle (changedInput base edit input physical) (changed base edit input physical).state b c k o
  have core:=WordHashCommonBackendOwnedFinishDual.reference_core dataWidth (changedInput base edit input physical) (changed base edit input physical)
  have frame:=WordHashCommonBackendOwnedFinishDual.reference_frame dataWidth (changedInput base edit input physical) (changed base edit input physical)
  rw [(WordHashCommonBackendOwnedMigrating.changed_context dataWidth base edit input physical).1] at core frame
  exact ⟨WordHashCommonBackendCPUOwnedCoreSpec.of_result dataWidth _ _ _ _ finished.1 core frame
    (WordHashCommonBackendOwnedOutputHeap.migrating_heap dataWidth base edit input physical) before.2.1,
    Nat.add_le_add before.2.2 finished.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base edit state valid hword).1 :=
  WordHashCommonBackendCPUOwnedFinishDual.valid_after dataWidth (changedRun dataWidth base edit state valid hword).1
    (changed_valid dataWidth base edit state valid hword)

end DynamicLexBFS.WordHashCommonBackendCPUOwnedMigrating
