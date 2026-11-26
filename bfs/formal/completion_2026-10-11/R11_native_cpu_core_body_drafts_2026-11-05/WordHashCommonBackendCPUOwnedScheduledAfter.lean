module
public import WordHashCommonBackendCPUOwnedCoreTag
public import WordHashCommonBackendCPUOwnedBatch
public import WordHashCommonBackendCPUFlow
public import WordHashCommonBackendOwnedScheduledPut

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedScheduledAfter
open WordHashLookupPacket (Word)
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
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPULookupLoop.factor WordHashCommonBackendCPUOwnedProtectedUnlink.visits
  WordHashCommonBackendCPUOwnedBatch.run WordHashCommonBackendCPUOwnedBatch.profile WordHashCommonBackendCPUOwnedBatch.bound

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (hword : 7<2^dataWidth)
    (before : Live dataWidth × Bool) (ready : Valid dataWidth before.1) (view : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.Outcome dataWidth) (bank : Rep dataWidth before.1.val.core.memory view)
    (control : WordHashCommonBackendControlState.Rep view.current.control physical.state)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input)
    (accepted : before.2=physical.accepted) (priorCost priorBound : Nat) (bounded : priorCost≤priorBound) :
    Result dataWidth (WordHashCommonBackendCPUFlow.accepted (WordHashCommonBackendCPUOwnedBatch.run dataWidth base hword 4) before ready).1
      (WordHashCommonBackendOwnedScheduledPut.finishInput base input physical)
      (WordHashCommonBackendOwnedScheduledPut.continuation base input physical).state ∧
      (WordHashCommonBackendCPUFlow.accepted (WordHashCommonBackendCPUOwnedBatch.run dataWidth base hword 4) before ready).2=
        (WordHashCommonBackendOwnedScheduledPut.continuation base input physical).accepted ∧
      WordHashCommonBackendCPUFlow.acceptedCost (fun state valid=>(WordHashCommonBackendCPUOwnedBatch.profile dataWidth base hword 4 state valid).2)
        before ready priorCost≤priorBound+(if physical.accepted then WordHashCommonBackendCPUOwnedBatch.bound dataWidth base 4 input physical.state else 0) := by
  have batch:=WordHashCommonBackendCPUOwnedBatch.correct_cost dataWidth base hword 4 before.1 ready view input physical.state bank control cache owned
  have selected:=WordHashCommonBackendCPUConditional.compose
    (fun (actual : Live dataWidth × Bool) (saved : Input dataWidth) (target : WordHashPhysicalControl.Outcome dataWidth)=>
      Result dataWidth actual.1 saved target.state ∧ actual.2=target.accepted)
    before.2 physical.accepted (WordHashCommonBackendCPUOwnedBatch.run dataWidth base hword 4 before.1 ready,true) (before.1,false)
    (WordHashCommonBackendOwnedBatch.outputInput base 4 input physical.state) input
    ⟨WordHashPhysicalBatchStages.stages base.val input.limit input.frame input.packet 4 physical.state,true⟩ ⟨physical.state,false⟩
    priorCost (WordHashCommonBackendCPUOwnedBatch.profile dataWidth base hword 4 before.1 ready).2 0
    priorBound (WordHashCommonBackendCPUOwnedBatch.bound dataWidth base 4 input physical.state) 0
    accepted ⟨batch.1,rfl⟩ ⟨⟨view,bank,control,cache,owned⟩,rfl⟩ bounded batch.2 (Nat.le_refl 0)
  have sameInput : (if physical.accepted then WordHashCommonBackendOwnedBatch.outputInput base 4 input physical.state else input)=
      WordHashCommonBackendOwnedScheduledPut.finishInput base input physical := by
    cases physical with
    | mk state flag => cases flag <;> rfl
  have samePhysical : (if physical.accepted then (⟨WordHashPhysicalBatchStages.stages base.val input.limit input.frame input.packet 4 physical.state,true⟩ : WordHashPhysicalControl.Outcome dataWidth)
      else ⟨physical.state,false⟩)=WordHashCommonBackendOwnedScheduledPut.continuation base input physical := by
    cases physical with
    | mk state flag => cases flag <;> rfl
  rw [sameInput,samePhysical] at selected
  exact ⟨selected.1.1,selected.1.2,selected.2⟩

end DynamicLexBFS.WordHashCommonBackendCPUOwnedScheduledAfter
