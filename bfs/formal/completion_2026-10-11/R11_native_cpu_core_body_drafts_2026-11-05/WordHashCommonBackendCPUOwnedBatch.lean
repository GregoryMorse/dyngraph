module
public import WordHashCommonBackendCPUOwnedCounterZero
public import WordHashCommonBackendCPUFiniteBatch
public import WordHashCommonBackendOwnedBatch

@[expose] public section

set_option autoImplicit false
set_option Elab.async false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedBatch
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedBatch (nextPhysical)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPULookupLoop.factor WordHashCommonBackendCPUOwnedProtectedUnlink.visits
  WordHashCommonBackendCPUOwnedCounterZero.run WordHashCommonBackendCPUOwnedCounterZero.profile
  WordHashCommonBackendCPUOwnedTransfer.run WordHashCommonBackendCPUOwnedTransfer.profile WordHashCommonBackendCPUOwnedTransfer.bound
  WordHashPhysicalControl.transfer WordHashCommonBackendOwnedTransfer.outputInput

def loopRun {S : Type} {P : S→Prop} (check : S→S×Bool) (checked : ∀ state,P state→P (check state).1)
    (move : (state : S)→P state→S) (moved : ∀ state valid,P (move state valid)) : Nat→(state : S)→P state→S :=
  WordHashCommonBackendCPUFiniteBatch.run check checked move moved

def loopCost {S : Type} {P : S→Prop} (check : S→S×Bool) (checked : ∀ state,P state→P (check state).1)
    (move : (state : S)→P state→S) (moved : ∀ state valid,P (move state valid))
    (checkCost : S→Nat) (moveCost : (state : S)→P state→Nat) : Nat→(state : S)→P state→Nat :=
  WordHashCommonBackendCPUFiniteBatch.cost check checked move moved checkCost moveCost

def run (dataWidth : Nat) (base : Word dataWidth) (hword : 7<2^dataWidth) : Nat→(state : Live dataWidth)→Valid dataWidth state→Live dataWidth :=
  loopRun (WordHashCommonBackendCPUOwnedCounterZero.run dataWidth .oldCount)
    (WordHashCommonBackendCPUOwnedCounterZero.valid_after dataWidth .oldCount)
    (fun state valid=>(WordHashCommonBackendCPUOwnedTransfer.run dataWidth base state valid hword).1)
    (fun state valid=>WordHashCommonBackendCPUOwnedTransfer.valid_after dataWidth base state valid hword)

def profile (dataWidth : Nat) (base : Word dataWidth) (hword : 7<2^dataWidth) : (remaining : Nat)→(state : Live dataWidth)→Valid dataWidth state→Live dataWidth × Nat :=
  fun remaining state valid=>(run dataWidth base hword remaining state valid,
    loopCost (WordHashCommonBackendCPUOwnedCounterZero.run dataWidth .oldCount)
      (WordHashCommonBackendCPUOwnedCounterZero.valid_after dataWidth .oldCount)
      (fun state valid=>(WordHashCommonBackendCPUOwnedTransfer.run dataWidth base state valid hword).1)
      (fun state valid=>WordHashCommonBackendCPUOwnedTransfer.valid_after dataWidth base state valid hword)
      (fun state=>(WordHashCommonBackendCPUOwnedCounterZero.profile dataWidth .oldCount state).2)
      (fun state valid=>(WordHashCommonBackendCPUOwnedTransfer.profile dataWidth base state valid hword).2) remaining state valid)

def bound (dataWidth : Nat) (base : Word dataWidth) : Nat→Input dataWidth→WordHashPhysicalControl.State dataWidth→Nat
  | 0,_,_ => 0
  | remaining+1,input,physical => 4+(if physical.oldCount.val=0 then 0 else
    WordHashCommonBackendCPUOwnedTransfer.bound dataWidth base input physical+
      bound dataWidth base remaining (WordHashCommonBackendOwnedTransfer.outputInput base input physical) (nextPhysical base input physical))

theorem run_zero (dataWidth : Nat) (base : Word dataWidth) (hword : 7<2^dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :
    run dataWidth base hword 0 state valid=state := rfl

theorem profile_zero (dataWidth : Nat) (base : Word dataWidth) (hword : 7<2^dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :
    (profile dataWidth base hword 0 state valid).2=0 := rfl

theorem profile_succ (dataWidth : Nat) (base : Word dataWidth) (hword : 7<2^dataWidth) (remaining : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) :
    (profile dataWidth base hword (remaining+1) state valid).2=
      let checked:=WordHashCommonBackendCPUOwnedCounterZero.run dataWidth .oldCount state
      let checkedValid:=WordHashCommonBackendCPUOwnedCounterZero.valid_after dataWidth .oldCount state valid
      (WordHashCommonBackendCPUOwnedCounterZero.profile dataWidth .oldCount state).2+(if checked.2 then 0 else
        (WordHashCommonBackendCPUOwnedTransfer.profile dataWidth base checked.1 checkedValid hword).2+
        (profile dataWidth base hword remaining (WordHashCommonBackendCPUOwnedTransfer.run dataWidth base checked.1 checkedValid hword).1
          (WordHashCommonBackendCPUOwnedTransfer.valid_after dataWidth base checked.1 checkedValid hword)).2) := rfl

theorem profile_erasure (dataWidth : Nat) (base : Word dataWidth) (hword : 7<2^dataWidth) (remaining : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) :
    (profile dataWidth base hword remaining state valid).1=run dataWidth base hword remaining state valid := rfl

attribute [local irreducible] loopRun loopCost run profile

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (hword : 7<2^dataWidth) :
    ∀ (remaining : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) (view : State dataWidth) (input : Input dataWidth)
      (physical : WordHashPhysicalControl.State dataWidth),
      Rep dataWidth state.val.core.memory view→WordHashCommonBackendControlState.Rep view.current.control physical→
      Cache dataWidth (backend dataWidth view)→OwnedRep view input→
      Result dataWidth (run dataWidth base hword remaining state valid) (WordHashCommonBackendOwnedBatch.outputInput base remaining input physical)
        (WordHashPhysicalBatchStages.stages base.val input.limit input.frame input.packet remaining physical) ∧
      (profile dataWidth base hword remaining state valid).2≤bound dataWidth base remaining input physical := by
  intro remaining state valid view input physical bank control cache owned
  have targetSucc : ∀ n (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth),
      WordHashPhysicalBatchStages.stages base.val input.limit input.frame input.packet (n+1) physical=
        if decide (physical.oldCount.val=0) then physical else
          WordHashPhysicalBatchStages.stages base.val (WordHashCommonBackendOwnedTransfer.outputInput base input physical).limit
            (WordHashCommonBackendOwnedTransfer.outputInput base input physical).frame (WordHashCommonBackendOwnedTransfer.outputInput base input physical).packet
            n (nextPhysical base input physical) := by
    intro n input physical
    simp only [WordHashPhysicalBatchStages.stages,decide_eq_true_eq]
    rw [WordHashCommonBackendOwnedBatch.stages_same_context dataWidth base n input
      (WordHashCommonBackendOwnedTransfer.outputInput base input physical) (nextPhysical base input physical)
      (WordHashCommonBackendOwnedCallerContext.transfer_output_context dataWidth base input physical)]
    rfl
  have checkCorrect : ∀ (state : Live dataWidth) (_valid : Valid dataWidth state) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth),
      Result dataWidth state input physical→Result dataWidth (WordHashCommonBackendCPUOwnedCounterZero.run dataWidth .oldCount state).1 input physical ∧
        (WordHashCommonBackendCPUOwnedCounterZero.run dataWidth .oldCount state).2=decide (physical.oldCount.val=0) ∧
        (WordHashCommonBackendCPUOwnedCounterZero.profile dataWidth .oldCount state).2≤4 := by
    intro state _valid input physical represented
    obtain ⟨view,b,c,k,o⟩:=represented
    exact WordHashCommonBackendCPUOwnedCounterZero.correct_cost dataWidth .oldCount state view input physical b c k o
  have moveCorrect : ∀ (state : Live dataWidth) (valid : Valid dataWidth state) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth),
      Result dataWidth state input physical→Result dataWidth (WordHashCommonBackendCPUOwnedTransfer.run dataWidth base state valid hword).1
        (WordHashCommonBackendOwnedTransfer.outputInput base input physical) (nextPhysical base input physical) ∧
        (WordHashCommonBackendCPUOwnedTransfer.profile dataWidth base state valid hword).2≤WordHashCommonBackendCPUOwnedTransfer.bound dataWidth base input physical := by
    intro state valid input physical represented
    obtain ⟨view,b,c,k,o⟩:=represented
    have actual:=WordHashCommonBackendCPUOwnedTransfer.correct_cost dataWidth base state valid hword view input physical b c k o
    exact ⟨actual.1,actual.2.2⟩
  have actual:=WordHashCommonBackendCPUFiniteBatch.refines (Result dataWidth)
    (WordHashCommonBackendCPUOwnedCounterZero.run dataWidth .oldCount)
    (WordHashCommonBackendCPUOwnedCounterZero.valid_after dataWidth .oldCount)
    (fun state valid=>(WordHashCommonBackendCPUOwnedTransfer.run dataWidth base state valid hword).1)
    (fun state valid=>WordHashCommonBackendCPUOwnedTransfer.valid_after dataWidth base state valid hword)
    (fun state=>(WordHashCommonBackendCPUOwnedCounterZero.profile dataWidth .oldCount state).2)
    (fun state valid=>(WordHashCommonBackendCPUOwnedTransfer.profile dataWidth base state valid hword).2)
    (fun physical=>decide (physical.oldCount.val=0)) (WordHashCommonBackendOwnedTransfer.outputInput base)
    (nextPhysical base) 4 (WordHashCommonBackendCPUOwnedTransfer.bound dataWidth base)
    (WordHashCommonBackendOwnedBatch.outputInput base)
    (fun n input physical=>WordHashPhysicalBatchStages.stages base.val input.limit input.frame input.packet n physical)
    (bound dataWidth base)
    (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
    (by intro n input physical;simp only [WordHashCommonBackendOwnedBatch.outputInput,decide_eq_true_eq])
    targetSucc (by intro n input physical;simp only [bound,decide_eq_true_eq])
    checkCorrect moveCorrect remaining state valid input physical ⟨view,bank,control,cache,owned⟩
  simpa only [run,profile,loopRun,loopCost] using actual

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (hword : 7<2^dataWidth) (remaining : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (run dataWidth base hword remaining state valid) := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth base hword remaining state ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedBatch
