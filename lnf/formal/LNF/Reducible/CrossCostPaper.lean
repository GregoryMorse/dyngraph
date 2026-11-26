module

public import LNF.Reducible.ChangeBoundedCost

public section

/-! L13 (paper claim `red:prop:cb`, clause (ii) for the cross extension): the paper form
`O((1 + E(δ)) d)` of the accepted cross-edge extension, as `back_collect_cost_paper` gives for the
back-edge insertion.  The collected body `δ` lies strictly below the header (the source's lift is not
the header, so the head is not a seed), so by proper-descendant in-degree positivity its length is at
most the degree sum `E(δ)` of the current graph with the cross edge.  Model as in `ChangeBoundedCost`:
unit cost per pop, per scanned non-back predecessor, per read, and `≤ d` per lift. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u

variable {V : Type u} [DecidableEq V]

/-- **Accepted cross extension in the paper's form**: at most `(d + 2)(1 + E(δ))`, `δ` the collected body. -/
theorem cross_collect_cost_paper (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (source target head : V) (valid : ValidInput (withBackEdge I source target true))
    (different : source ≠ head) (body : List V)
    (collected : collectValidate
      (maintainedCrossSourceCollection I registered unique state forest source target head) = some body) :
    let strict := maintained_strict_headers I registered unique state forest
    liftCost I.jungle state.headers strict head source +
        collectWork (maintainedCrossSourceCollection I registered unique state forest source target head)
          (liftCost I.jungle state.headers strict head) body ≤
      (jungleDepth I.jungle I.vertices + 2) * (1 + degreeWork (withBackEdge I source target true) body) := by
  intro strict
  have cost := cross_collect_cost I registered unique state forest source target head body
  have noSelf : (maintainedCrossSourceCollection I registered unique state forest source target head).seeds
      (maintainedCrossSourceCollection I registered unique state forest source target head).head = false := by
    have lift : findLoopHead I.jungle state.headers strict source head ≠ head :=
      findLoopHead_ne_head I.jungle state.headers strict source head different
    show decide (findLoopHead I.jungle state.headers strict source head = head) = false
    simp [lift]
  have excludes := collected_body_excludes_head _ registered noSelf collected
  have below : ∀ v, v ∈ body → I.jungle.Anc head v ∧ head ≠ v := by
    intro v member
    refine ⟨(ancestor_iff_interval I.jungle head v).mpr
      (of_decide_eq_true (collected_body_allowed _ registered collected member)), ?_⟩
    intro same
    subst same
    exact excludes member
  have len := body_length_le_degree (withBackEdge I source target true) valid registered head body below
  dsimp only at cost
  have e : (jungleDepth I.jungle I.vertices + 2) * (1 + degreeWork (withBackEdge I source target true) body) =
      (jungleDepth I.jungle I.vertices + 2) + (jungleDepth I.jungle I.vertices + 2) *
        degreeWork (withBackEdge I source target true) body := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [e]
  have e2 : (jungleDepth I.jungle I.vertices + 2) * degreeWork (withBackEdge I source target true) body =
      (jungleDepth I.jungle I.vertices + 1) * degreeWork (withBackEdge I source target true) body +
        degreeWork (withBackEdge I source target true) body := by
    rw [Nat.add_mul (jungleDepth I.jungle I.vertices + 1) 1, Nat.one_mul]
  omega

end LNF.Reducible
