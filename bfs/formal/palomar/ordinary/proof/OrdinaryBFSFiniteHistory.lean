module
public import OrdinaryBFSInitializedHistory

@[expose] public section

set_option autoImplicit false

/-! BFS:37. Valid adjacency rows and endpoints in the fixed vertex set
admit every finite update sequence. Reachability stays inside the set,
so the insertion budget follows from the number of vertices. -/
namespace DynamicLexBFS.OrdinaryBFSFiniteHistory
open OrdinaryBFSInitializedHistory OrdinaryBFSMixedStep OrdinaryBFSMixedHistory Completion
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
def Endpoints (vertices : List α) : Update α → Prop
  | .add x y _ | .remove x y _ => x ∈ vertices ∧ y ∈ vertices

def ExactRows (E : α → α → Bool) (op : Update α) : Prop :=
  match op with
  | .add _ _ succ => ∀ p v, v ∈ succ p ↔ graphAfter E op p v = true
  | .remove _ _ pred => ∀ v p, p ∈ pred v ↔ graphAfter E op p v = true

def GoodInputs (vertices : List α) (E : α → α → Bool) : List (Update α) → Prop
  | [] => True
  | op::ops => Endpoints vertices op ∧ ExactRows E op ∧ GoodInputs vertices (graphAfter E op) ops

theorem graph_after_closed (E : α → α → Bool) (vertices : List α) (op : Update α)
    (closed : Closed E vertices) (ends : Endpoints vertices op) : Closed (graphAfter E op) vertices := by
  intro u member v edge
  cases op with
  | add x y succ =>
    by_cases tail : u = x
    · subst u
      by_cases head : v = y
      · exact head.symm ▸ ends.2
      · exact closed x member v (by simpa [graphAfter,Dynamic.update,Dynamic.changed,head] using edge)
    · exact closed u member v (by simpa [graphAfter,Dynamic.update,tail] using edge)
  | remove x y pred =>
    exact closed u member v (ArxivBFSMonotonic.delete_included E x y u v edge)

theorem admitted_inputs (r : α) (vertices : List α) (E : α → α → Bool) (ops : List (Update α))
    (root : r ∈ vertices) (closed : Closed E vertices) (input : GoodInputs vertices E ops) :
    Admitted r vertices E ops := by
  induction ops generalizing E with
  | nil => trivial
  | cons op rest ih =>
    obtain ⟨ends,rows,tail⟩ := input
    have next := graph_after_closed E vertices op closed ends
    refine ⟨?_,ih (graphAfter E op) next tail⟩
    cases op with
    | add x y succ =>
      refine ⟨rows,?_⟩
      intro v walk
      induction walk with
      | root => exact root
      | @step u v _ edge prior => exact next u prior v edge
    | remove x y pred => exact rows

theorem finite_history_total (E : α → α → Bool) (succ : α → List α) (r : α) (vertices : List α)
    (root : r ∈ vertices) (closed : Closed E vertices) (rows : ∀ u v, v ∈ succ u ↔ E u v = true)
    (ops : List (Update α)) (input : GoodInputs vertices E ops) :
    ∃ initial final, initializeCertificate succ r vertices = some initial ∧
      CheckedExecution r vertices E initial ops final ∧ ValidCertificate (graphAfterHistory E ops) r final :=
  initialized_mixed_total E succ r vertices root closed rows ops (admitted_inputs r vertices E ops root closed input)

end DynamicLexBFS.OrdinaryBFSFiniteHistory
