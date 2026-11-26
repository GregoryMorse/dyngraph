module
public import WordHashCommonBackendOwnedFinishDual
public import WordHashCommonBackendOwnedScheduleContext

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedMigrating
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

inductive Edit where
  | put
  | erase

def changed {dataWidth : Nat} (base : Word dataWidth) (edit : Edit) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.Outcome dataWidth :=
  match edit with
  | .put => WordHashPhysicalSchedule.put base.val input.limit input.frame input.packet input.value input.next physical
  | .erase => WordHashPhysicalSchedule.erase base.val input.limit input.frame input.packet input.value physical

def changedInput {dataWidth : Nat} (base : Word dataWidth) (edit : Edit) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  match edit with
  | .put => WordHashCommonBackendOwnedScheduledPut.outputInput base input physical
  | .erase => WordHashCommonBackendOwnedScheduledErase.outputInput base input physical

def reference {dataWidth : Nat} (base : Word dataWidth) (edit : Edit) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalCore.Outcome dataWidth :=
  WordHashPhysicalCore.finishDual input.frame (changed base edit input physical)

def outputInput {dataWidth : Nat} (base : Word dataWidth) (edit : Edit) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  WordHashCommonBackendOwnedFinishDual.outputInput (changedInput base edit input physical)
    (changed base edit input physical).state

def priorCharge {dataWidth : Nat} (base : Word dataWidth) (edit : Edit) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  match edit with
  | .put => WordHashCommonBackendOwnedScheduledPut.charge base input physical
  | .erase => WordHashCommonBackendOwnedScheduledErase.charge base input physical

def charge {dataWidth : Nat} (base : Word dataWidth) (edit : Edit) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  priorCharge base edit input physical+WordHashCommonBackendOwnedFinishDual.bound+1+1

def run (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : (State dataWidth×Bool)×Nat :=
  let completed:=match edit with
    | .put => WordHashCommonBackendOwnedFinishDual.outcome dataWidth
        (WordHashCommonBackendOwnedScheduledPut.run dataWidth base state ready hword)
    | .erase => WordHashCommonBackendOwnedFinishDual.outcome dataWidth
        (WordHashCommonBackendOwnedScheduledErase.run dataWidth base state ready hword)
  (completed.1,completed.2+1)

theorem changed_context (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendOwnedCallerContext.SameContext input (changedInput base edit input physical) := by
  cases edit with
  | put => exact WordHashCommonBackendOwnedScheduleContext.put_output dataWidth base input physical
  | erase => exact WordHashCommonBackendOwnedScheduleContext.erase_output dataWidth base input physical

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    WordHashCommonBackendCore.CoreRep dataWidth (run dataWidth base edit state ready hword).1.1.current.control.bank.bank.backend
      (reference base edit input physical).core ∧
    Cache dataWidth (run dataWidth base edit state ready hword).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth base edit state ready hword).1.1 (outputInput base edit input physical) ∧
    (outputInput base edit input physical).frame=(reference base edit input physical).frame ∧
    (run dataWidth base edit state ready hword).1.2=(reference base edit input physical).accepted ∧
    (run dataWidth base edit state ready hword).2≤charge base edit input physical := by
  cases edit with
  | put =>
    have hs:=WordHashCommonBackendOwnedScheduledPut.run_correct_cost dataWidth base state ready hword input physical h cache owned
    have hf:=WordHashCommonBackendOwnedFinishDual.outcome_correct_cost dataWidth
      (WordHashCommonBackendOwnedScheduledPut.run dataWidth base state ready hword)
      (WordHashCommonBackendOwnedScheduledPut.outputInput base input physical)
      (changed base .put input physical) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 _ hs.2.2.2.2
    rw [(WordHashCommonBackendOwnedScheduleContext.put_output dataWidth base input physical).1] at hf
    exact ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1,hf.2.2.2.2.1,Nat.add_le_add_right hf.2.2.2.2.2 1⟩
  | erase =>
    have hs:=WordHashCommonBackendOwnedScheduledErase.run_correct_cost dataWidth base state ready hword input physical h cache owned
    have hf:=WordHashCommonBackendOwnedFinishDual.outcome_correct_cost dataWidth
      (WordHashCommonBackendOwnedScheduledErase.run dataWidth base state ready hword)
      (WordHashCommonBackendOwnedScheduledErase.outputInput base input physical)
      (changed base .erase input physical) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 _ hs.2.2.2.2
    rw [(WordHashCommonBackendOwnedScheduleContext.erase_output dataWidth base input physical).1] at hf
    exact ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1,hf.2.2.2.2.1,Nat.add_le_add_right hf.2.2.2.2.2 1⟩

theorem reference_exact (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (input : Input dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) :
    reference base edit input (WordHashPhysicalCore.control input.frame physical)=
      WordHashPhysicalCore.finishDual input.frame
        (WordHashPhysicalCore.migrating base.val input.limit input.frame input.packet
          (match edit with | .put => .put input.value input.next | .erase => .erase input.value) physical) := by
  cases edit <;> rfl

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth base edit state ready hword).1.1 := by
  cases edit with
  | put =>
    exact WordHashCommonBackendOwnedFinishDual.outcome_ready dataWidth
      (WordHashCommonBackendOwnedScheduledPut.run dataWidth base state ready hword)
      (WordHashCommonBackendOwnedScheduledPut.run_ready dataWidth base state ready hword)
  | erase =>
    exact WordHashCommonBackendOwnedFinishDual.outcome_ready dataWidth
      (WordHashCommonBackendOwnedScheduledErase.run dataWidth base state ready hword)
      (WordHashCommonBackendOwnedScheduledErase.run_ready dataWidth base state ready hword)

end DynamicLexBFS.WordHashCommonBackendOwnedMigrating
