module
public import WordHashCommonBackendCPUOwnedCoreTag
public import WordHashCommonBackendCPUOwnedScheduledAfter
public import WordHashCommonBackendCPUFlow
public import WordHashCommonBackendCPUOwnedBatch
public import WordHashCommonBackendOwnedScheduledPut

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedScheduledPut
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedScheduledPut (edited)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPULookupLoop.factor WordHashCommonBackendCPUOwnedProtectedUnlink.visits
  WordHashCommonBackendCPUOwnedDual.run WordHashCommonBackendCPUOwnedDual.profile WordHashCommonBackendCPUOwnedDual.bound
  WordHashCommonBackendCPUOwnedBatch.run WordHashCommonBackendCPUOwnedBatch.profile WordHashCommonBackendCPUOwnedBatch.bound

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Bool :=
  WordHashCommonBackendCPUFlow.accepted (WordHashCommonBackendCPUOwnedBatch.run dataWidth base hword 4)
    (WordHashCommonBackendCPUOwnedDual.run dataWidth base state valid hword)
    (WordHashCommonBackendCPUOwnedDual.valid_after dataWidth base state valid hword)

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : (Live dataWidth × Bool) × Nat :=
  (run dataWidth base state valid hword,WordHashCommonBackendCPUFlow.acceptedCost
    (fun state valid=>(WordHashCommonBackendCPUOwnedBatch.profile dataWidth base hword 4 state valid).2)
    (WordHashCommonBackendCPUOwnedDual.run dataWidth base state valid hword)
    (WordHashCommonBackendCPUOwnedDual.valid_after dataWidth base state valid hword)
    (WordHashCommonBackendCPUOwnedDual.profile dataWidth base state valid hword).2)

def reference (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.Outcome dataWidth :=
  let before:=edited base input physical
  let after:=WordHashCommonBackendOwnedDual.outputInput base input physical
  if before.accepted then ⟨WordHashPhysicalBatchStages.stages base.val after.limit after.frame after.packet 4 before.state,true⟩ else ⟨before.state,false⟩

def outputInput (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  let before:=edited base input physical
  let after:=WordHashCommonBackendOwnedDual.outputInput base input physical
  if before.accepted then WordHashCommonBackendOwnedBatch.outputInput base 4 after before.state else after

def bound (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  WordHashCommonBackendCPUOwnedDual.bound dataWidth base input physical+(if (edited base input physical).accepted then
    WordHashCommonBackendCPUOwnedBatch.bound dataWidth base 4 (WordHashCommonBackendOwnedDual.outputInput base input physical) (edited base input physical).state else 0)

theorem reference_eq (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    reference dataWidth base input physical=WordHashCommonBackendOwnedScheduledPut.reference base input physical := by
  unfold reference WordHashCommonBackendOwnedScheduledPut.reference WordHashCommonBackendOwnedScheduledPut.continuation
  generalize before_eq : edited base input physical = before
  cases before with
  | mk state accepted => cases accepted <;> rfl

theorem input_eq (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    outputInput dataWidth base input physical=WordHashCommonBackendOwnedScheduledPut.outputInput base input physical := by
  unfold outputInput WordHashCommonBackendOwnedScheduledPut.outputInput WordHashCommonBackendOwnedScheduledPut.finishInput
  generalize before_eq : edited base input physical = before
  cases before with
  | mk state accepted => cases accepted <;> rfl

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth base state valid hword).1 (WordHashCommonBackendOwnedScheduledPut.outputInput base input physical)
      (WordHashPhysicalSchedule.put base.val input.limit input.frame input.packet input.value input.next physical).state ∧
      (run dataWidth base state valid hword).2=(WordHashPhysicalSchedule.put base.val input.limit input.frame input.packet input.value input.next physical).accepted ∧
      (profile dataWidth base state valid hword).2≤bound dataWidth base input physical := by
  have before:=WordHashCommonBackendCPUOwnedDual.correct_cost dataWidth base state valid hword view input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=before.1
  have after:=WordHashCommonBackendCPUOwnedScheduledAfter.correct_cost dataWidth base hword
    (WordHashCommonBackendCPUOwnedDual.run dataWidth base state valid hword)
    (WordHashCommonBackendCPUOwnedDual.valid_after dataWidth base state valid hword) middle
    (WordHashCommonBackendOwnedDual.outputInput base input physical) (edited base input physical) b c k o before.2.1
    (WordHashCommonBackendCPUOwnedDual.profile dataWidth base state valid hword).2
    (WordHashCommonBackendCPUOwnedDual.bound dataWidth base input physical) before.2.2
  have result : Result dataWidth (run dataWidth base state valid hword).1 (WordHashCommonBackendOwnedScheduledPut.outputInput base input physical)
      (WordHashCommonBackendOwnedScheduledPut.reference base input physical).state ∧
      (run dataWidth base state valid hword).2=(WordHashCommonBackendOwnedScheduledPut.reference base input physical).accepted ∧
      (profile dataWidth base state valid hword).2≤bound dataWidth base input physical := by
    simpa only [run,profile,bound,WordHashCommonBackendOwnedScheduledPut.outputInput,WordHashCommonBackendOwnedScheduledPut.reference] using after
  rw [WordHashCommonBackendOwnedScheduledPut.reference_exact dataWidth base input physical hword] at result
  exact result

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base state valid hword).1 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth base state ⟨view,bank,cache,input,physical,control,owned⟩ hword view input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedScheduledPut
