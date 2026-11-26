module

public import LNF.Reachability
public import Reducibility

public section

/-! The classical reducibility part of the reducible deletion lemma.
Equivalence to successful jungle collapse and algorithmic acceptance are
tracked separately in the ledger. -/

set_option autoImplicit false

namespace LNF.Reducible

open ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem dominance_under_deletion {E F : V → V → Prop} {root x target : V}
    (subset : ∀ a b, F a b → E a b) (dom : Dominates E root x target) :
    Dominates F root x target := by
  rcases dom with atRoot | atTarget | avoids
  · exact Or.inl atRoot
  · exact Or.inr (Or.inl atTarget)
  · refine Or.inr (Or.inr ?_)
    intro walk
    exact avoids (reach_mono (fun a b e => ⟨e.1, e.2.1,
      subset a b e.2.2⟩) walk)

theorem hu_under_deletion {E F : V → V → Prop} {root : V}
    (subset : ∀ a b, F a b → E a b) (hu : HUreducible E root) :
    HUreducible F root := by
  rcases hu with ⟨A, retained, acyclic, omitted⟩
  let B : V → V → Prop := fun a b => A a b ∧ F a b
  refine ⟨B, fun _ _ edge => edge.2, ?_, ?_⟩
  · intro a b edge walk
    exact acyclic a b edge.1 (reach_mono (fun _ _ e => e.1) walk)
  · intro a b edge missing
    have notA : ¬ A a b := fun old => missing ⟨old, edge⟩
    exact dominance_under_deletion subset (omitted a b (subset a b edge) notA)

theorem remove_preserves_hu {E : V → V → Prop} {root x y : V}
    (hu : HUreducible E root) : HUreducible (LNF.removeEdge E x y) root :=
  hu_under_deletion (fun _ _ e => e.1) hu

end LNF.Reducible
