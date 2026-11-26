module
public import OrdinaryBFSMixedStep

@[expose] public section

set_option autoImplicit false

/-! BFS:37 and S06.histories. The same certificate relation holds at
every prefix of a finite mixed history of the actual update routines. -/
namespace DynamicLexBFS.OrdinaryBFSMixedHistory
open OrdinaryBFSMixedStep
variable {α : Type} [DecidableEq α]

def graphAfterHistory (E : α → α → Bool) : List (Update α) → α → α → Bool
  | [] => E
  | op::ops => graphAfterHistory (graphAfter E op) ops

def Admitted (r : α) (vertices : List α) (E : α → α → Bool) : List (Update α) → Prop
  | [] => True
  | op::ops => Inputs E r vertices op ∧ Admitted r vertices (graphAfter E op) ops

inductive CheckedExecution (r : α) (vertices : List α) :
    (α → α → Bool) → Certificate α → List (Update α) → Certificate α → Prop where
  | nil (E : α → α → Bool) (state : Certificate α) (valid : ValidCertificate E r state) :
      CheckedExecution r vertices E state [] state
  | cons (E : α → α → Bool) (before middle final : Certificate α) (op : Update α) (rest : List (Update α))
      (valid : ValidCertificate E r before) (head : Evaluates r (vertices.length+1) op before middle)
      (tail : CheckedExecution r vertices (graphAfter E op) middle rest final) :
      CheckedExecution r vertices E before (op::rest) final

theorem mixed_total (r : α) (vertices : List α) (E : α → α → Bool) (state : Certificate α)
    (valid : ValidCertificate E r state) (ops : List (Update α)) (input : Admitted r vertices E ops) :
    ∃ final, CheckedExecution r vertices E state ops final ∧ ValidCertificate (graphAfterHistory E ops) r final := by
  induction ops generalizing E state with
  | nil => exact ⟨state,.nil E state valid,valid⟩
  | cons op rest ih =>
    obtain ⟨stepInput,tailInput⟩ := input
    obtain ⟨middle,head,now⟩ := step_total E r vertices state valid op stepInput
    obtain ⟨final,tail,stored⟩ := ih (graphAfter E op) middle now tailInput
    exact ⟨final,.cons E state middle final op rest valid head tail,stored⟩

end DynamicLexBFS.OrdinaryBFSMixedHistory
