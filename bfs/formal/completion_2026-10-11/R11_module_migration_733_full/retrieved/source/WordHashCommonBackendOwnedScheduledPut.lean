module
public import WordHashCommonBackendOwnedBatch
public import WordHashPhysicalFourStageCore

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedScheduledPut
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedCallerContext (SameContext)

attribute [local irreducible] WordHashCommonBackendOwnedDual.run
  WordHashCommonBackendOwnedBatch.run WordHashPhysicalControl.dual

def edited {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.Outcome dataWidth :=
  WordHashPhysicalControl.dual base.val input.limit input.frame input.packet input.value input.next physical

def continuation {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (before : WordHashPhysicalControl.Outcome dataWidth) : WordHashPhysicalControl.Outcome dataWidth :=
  match before.accepted with
  | false => before
  | true => ⟨WordHashPhysicalBatchStages.stages base.val input.limit input.frame input.packet 4 before.state,true⟩

theorem continuation_context (dataWidth : Nat) (base : Word dataWidth) (before after : Input dataWidth)
    (physical : WordHashPhysicalControl.Outcome dataWidth) (same : SameContext before after) :
    continuation base after physical=continuation base before physical := by
  cases h : physical.accepted with
  | false => simp only [continuation,h]
  | true => simp only [continuation,h]; rw [same.1,same.2.1,same.2.2]

def finishInput {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.Outcome dataWidth) : Input dataWidth :=
  match physical.accepted with
  | false => input
  | true => WordHashCommonBackendOwnedBatch.outputInput base 4 input physical.state

def finishCharge {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.Outcome dataWidth) (prior : Nat) : Nat :=
  match physical.accepted with
  | false => prior+1
  | true => prior+1+WordHashCommonBackendOwnedBatch.charge base 4 input physical.state+1

def reference {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.Outcome dataWidth :=
  continuation base (WordHashCommonBackendOwnedDual.outputInput base input physical) (edited base input physical)

theorem reference_exact (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (hword : 7<2^dataWidth) :
    reference base input physical=WordHashPhysicalSchedule.put base.val input.limit input.frame input.packet
      input.value input.next physical := by
  unfold reference
  rw [continuation_context dataWidth base input (WordHashCommonBackendOwnedDual.outputInput base input physical)
    (edited base input physical) (WordHashCommonBackendOwnedCallerContext.dual_output_context dataWidth base input physical)]
  rw [WordHashPhysicalFourStageCore.put_eq dataWidth base.val input.limit input.frame input.packet
    input.value input.next physical (by omega)]
  unfold continuation edited WordHashPhysicalFourStageCore.put
  dsimp only
  generalize result : WordHashPhysicalControl.dual base.val input.limit input.frame input.packet input.value input.next physical=outcome
  cases outcome with
  | mk state accepted => cases accepted <;> rfl

def outputInput {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  finishInput base (WordHashCommonBackendOwnedDual.outputInput base input physical) (edited base input physical)

def charge {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  finishCharge base (WordHashCommonBackendOwnedDual.outputInput base input physical) (edited base input physical)
    (WordHashCommonBackendOwnedDual.charge base input physical)

def finish (dataWidth : Nat) (base : Word dataWidth) (hword : 7<2^dataWidth)
    (before : (State dataWidth×Bool)×Nat) (ready : Ready dataWidth before.1.1) : (State dataWidth×Bool)×Nat :=
  match before.1.2 with
  | false => (before.1,before.2+1)
  | true => WordHashCommonBackendOwnedDualResult.tag dataWidth true (before.2+1)
      (WordHashCommonBackendOwnedBatch.run dataWidth base hword 4 before.1.1 ready)

theorem finish_correct_cost (dataWidth : Nat) (base : Word dataWidth) (hword : 7<2^dataWidth)
    (before : (State dataWidth×Bool)×Nat) (ready : Ready dataWidth before.1.1) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.Outcome dataWidth) (prior : Nat)
    (h : Rep before.1.1.current.control physical.state)
    (cache : Cache dataWidth before.1.1.current.control.bank.bank.backend) (owned : OwnedRep before.1.1 input)
    (accepted : before.1.2=physical.accepted) (bounded : before.2≤prior) :
    Rep (finish dataWidth base hword before ready).1.1.current.control (continuation base input physical).state ∧
    Cache dataWidth (finish dataWidth base hword before ready).1.1.current.control.bank.bank.backend ∧
    OwnedRep (finish dataWidth base hword before ready).1.1 (finishInput base input physical) ∧
    (finish dataWidth base hword before ready).1.2=(continuation base input physical).accepted ∧
    (finish dataWidth base hword before ready).2≤finishCharge base input physical prior := by
  cases outcome : physical.accepted with
  | false =>
    have test : before.1.2=false := accepted.trans outcome
    simp only [finish,test,continuation,outcome,finishInput,finishCharge]
    exact ⟨h,cache,owned,True.intro,Nat.add_le_add_right bounded 1⟩
  | true =>
    have test : before.1.2=true := accepted.trans outcome
    have hb:=WordHashCommonBackendOwnedBatch.run_correct_cost dataWidth base hword 4 before.1.1 ready
      input physical.state h cache owned
    have tagged:=WordHashCommonBackendOwnedDualResult.tag_correct_cost dataWidth true (before.2+1) (prior+1)
      (WordHashCommonBackendOwnedBatch.run dataWidth base hword 4 before.1.1 ready)
      (WordHashCommonBackendOwnedBatch.outputInput base 4 input physical.state)
      (WordHashPhysicalBatchStages.stages base.val input.limit input.frame input.packet 4 physical.state)
      (WordHashCommonBackendOwnedBatch.charge base 4 input physical.state)
      (Nat.add_le_add_right bounded 1) hb
    simpa only [finish,test,continuation,outcome,finishInput,finishCharge] using tagged

def run (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : (State dataWidth×Bool)×Nat :=
  finish dataWidth base hword (WordHashCommonBackendOwnedDual.run dataWidth base state ready hword)
    (WordHashCommonBackendOwnedDual.run_ready dataWidth base state ready hword)

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run dataWidth base state ready hword).1.1.current.control
      (WordHashPhysicalSchedule.put base.val input.limit input.frame input.packet input.value input.next physical).state ∧
    Cache dataWidth (run dataWidth base state ready hword).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth base state ready hword).1.1 (outputInput base input physical) ∧
    (run dataWidth base state ready hword).1.2=
      (WordHashPhysicalSchedule.put base.val input.limit input.frame input.packet input.value input.next physical).accepted ∧
    (run dataWidth base state ready hword).2≤charge base input physical := by
  have hd:=WordHashCommonBackendOwnedDual.run_correct_cost dataWidth base state ready hword input physical h cache owned
  have hf:=finish_correct_cost dataWidth base hword (WordHashCommonBackendOwnedDual.run dataWidth base state ready hword)
    (WordHashCommonBackendOwnedDual.run_ready dataWidth base state ready hword)
    (WordHashCommonBackendOwnedDual.outputInput base input physical) (edited base input physical)
    (WordHashCommonBackendOwnedDual.charge base input physical) hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2
  change Rep _ (reference base input physical).state ∧ _ ∧ _ ∧ _=(reference base input physical).accepted ∧ _ at hf
  rw [reference_exact dataWidth base input physical hword] at hf
  exact hf

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth base state ready hword).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth base state ⟨cache,input,physical,h,owned⟩ hword input physical h cache owned
  exact ⟨hp.2.1,outputInput base input physical,
    (WordHashPhysicalSchedule.put base.val input.limit input.frame input.packet input.value input.next physical).state,
    hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedScheduledPut
