module
public import PaperFrontend

@[expose] public section

/-! S02.correct/S02.termination, for LEX:thm:correct and
LEX:extra:mixed_sequences. Construct executions from initialization through
arbitrary finite valid registered-edge edits. Input laws describe graph data
and endpoints; they never supply a next stored invariant or a terminating run.
Growing-universe endpoint registration remains a separate required case. -/
namespace DynamicLexBFS.PaperRegisteredSequence
open Completion
variable {α : Type} [DecidableEq α]

structure Edit (α : Type) where
  ins : Bool
  x : α
  y : α
  succ : α → List α
  pred : α → List α

def after (E : α → α → Bool) (edit : Edit α) : α → α → Bool :=
  Dynamic.update edit.ins E edit.x edit.y

structure Input (E : α → α → Bool) (V : List α) (edit : Edit α) : Prop where
  endpoints : edit.x ∈ V ∧ edit.y ∈ V
  successors : ∀ v w, w ∈ edit.succ v ↔ after E edit v w = true
  successorUnique : ∀ v, (edit.succ v).Nodup
  predecessors : ∀ v p, p ∈ edit.pred v ↔ after E edit p v = true

def ValidStream (V : List α) : (α → α → Bool) → List (Edit α) → Prop
  | _, [] => True
  | E, edit :: rest => Input E V edit ∧ ValidStream V (after E edit) rest

def finalGraph : (α → α → Bool) → List (Edit α) → (α → α → Bool)
  | E, [] => E
  | E, edit :: rest => finalGraph (after E edit) rest

theorem closed_after (E : α → α → Bool) (V : List α) (edit : Edit α)
    (hc : Closed E V) (he : edit.x ∈ V ∧ edit.y ∈ V) : Closed (after E edit) V := by
  intro u hu v huv
  by_cases hv : v = edit.y
  · simpa only [hv] using he.2
  · apply hc u hu v
    dsimp only [after] at huv
    unfold Dynamic.update at huv
    split at huv
    next h => subst u; simpa only [Dynamic.changed,ite_eq_right hv] using huv
    next => exact huv

/-- Each transition is exactly the actual frontend call. Its order/proof
index only supplies the certificate support proof and does not select a
different runtime result (dispatch_independent_order proves this directly). -/
inductive Runs (r : α) (V : List α) :
    (α → α → Bool) → PaperLexCore.State α → List (Edit α) → PaperLexCore.State α → Prop where
  | nil (E state) : Runs r V E state [] state
  | cons (E state order) (hm : PaperLexCore.Model E r V order state)
      (edit : Edit α) (rest : List (Edit α)) (final : PaperLexCore.State α)
      (tail : Runs r V (after E edit)
        (PaperFrontend.stateAfter state
          (PaperFrontend.dispatch edit.ins E r edit.x edit.y V order state hm edit.succ edit.pred)) rest final) :
      Runs r V E state (edit :: rest) final

theorem run_exists (r : α) (V : List α) (E : α → α → Bool)
    (state : PaperLexCore.State α) (order : List α) (hm : PaperLexCore.Model E r V order state)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Closed E V) (edits : List (Edit α))
    (hv : ValidStream V E edits) :
    ∃ final, Runs r V E state edits final ∧
      ∃ selected, PaperLexCore.Model (finalGraph E edits) r V selected final := by
  induction edits generalizing E state order with
  | nil => exact ⟨state,.nil E state,order,hm⟩
  | cons edit rest ih =>
    have hclosed := closed_after E V edit hc hv.1.endpoints
    have hstep := PaperFrontend.dispatch_preserves edit.ins E r edit.x edit.y V order state hm
      edit.succ edit.pred hr hn hv.1.endpoints hv.1.successors hv.1.successorUnique hv.1.predecessors hclosed
    obtain ⟨nextOrder,hnext⟩ := hstep
    let next := PaperFrontend.stateAfter state
      (PaperFrontend.dispatch edit.ins E r edit.x edit.y V order state hm edit.succ edit.pred)
    obtain ⟨final,htail,selected,hfinal⟩ := ih (after E edit) next nextOrder hnext hclosed hv.2
    exact ⟨final,.cons E state order hm edit rest final htail,selected,hfinal⟩

theorem run_unique (r : α) (V : List α) (E : α → α → Bool) (state : PaperLexCore.State α)
    (edits : List (Edit α)) (left right : PaperLexCore.State α)
    (hl : Runs r V E state edits left) (hr : Runs r V E state edits right) : left = right := by
  induction hl generalizing right with
  | nil E state => cases hr; rfl
  | cons E state order hm edit rest final tail ih =>
    cases hr with
    | cons _ _ otherOrder otherModel _ _ _ otherTail => exact ih _ otherTail

theorem run_sound (r : α) (V : List α) (E : α → α → Bool)
    (state : PaperLexCore.State α) (order : List α) (hm : PaperLexCore.Model E r V order state)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Closed E V) (edits : List (Edit α))
    (hv : ValidStream V E edits) (final : PaperLexCore.State α) (execution : Runs r V E state edits final) :
    ∃ selected, PaperLexCore.Model (finalGraph E edits) r V selected final := by
  obtain ⟨good,hgood,selected,hmodel⟩ := run_exists r V E state order hm hr hn hc edits hv
  have he := run_unique r V E state edits good final hgood execution
  rw [← he]
  exact ⟨selected,hmodel⟩

theorem initialized_run (E : α → α → Bool) (initialSucc initialPred : α → List α)
    (r : α) (V : List α) (edits : List (Edit α))
    (hsucc : ∀ v w, w ∈ initialSucc v ↔ E v w = true) (hsn : ∀ v, (initialSucc v).Nodup)
    (hpred : ∀ v p, p ∈ initialPred v ↔ E p v = true) (hc : Closed E V)
    (hr : r ∈ V) (hn : V.Nodup) (hv : ValidStream V E edits) :
    ∃ final, Runs r V E (PaperLexCore.create initialSucc initialPred r V).state edits final ∧
      ∃ selected, PaperLexCore.Model (finalGraph E edits) r V selected final := by
  have hinit := PaperLexCore.initialize_correct_charge E initialSucc initialPred r V hsucc hsn hpred hc hr hn
  exact run_exists r V E (PaperLexCore.create initialSucc initialPred r V).state
    (PaperLexCore.create initialSucc initialPred r V).suffix hinit.1 hr hn hc edits hv

end DynamicLexBFS.PaperRegisteredSequence
