module
public import FiniteGraph

@[expose] public section

/-! The Hecht--Ullman partition predicate used by the paper.  This module
does not yet prove its equivalence to a T1/T2 contraction procedure. -/

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- No edge can close a directed walk into a cycle. -/
def Acyclic (F : V → V → Prop) : Prop :=
  ∀ u v, F u v → ¬ Reach F v u

theorem acyclic_no_loop {F : V → V → Prop} (h : Acyclic F)
    {u : V} (edge : F u u) : False :=
  (h u u edge) Reach.refl

/-- The partition characterization: retained edges are acyclic; every
    omitted edge points to a dominator of its tail. -/
def HUreducible (E : V → V → Prop) (root : V) : Prop :=
  ∃ F : V → V → Prop,
    (∀ u v, F u v → E u v) ∧
    Acyclic F ∧
    (∀ u v, E u v → ¬ F u v → Dominates E root v u)

/-- The paper's loop-irrelevance claim for the exact Hecht--Ullman
    partition predicate, with endpoint domination handled explicitly. -/
theorem hu_eraseLoops_iff {n : Nat} (G : Adjacency n) (root : Fin n) :
    HUreducible (Arc (eraseLoops G)) root ↔ HUreducible (Arc G) root := by
  constructor
  · intro ⟨F, subset, acyclic, back⟩
    refine ⟨F, ?_, acyclic, ?_⟩
    · intro u v edge
      exact ((arc_eraseLoops_iff G u v).mp (subset u v edge)).2
    · intro u v edge hnot
      by_cases heq : u = v
      · subst v
        exact Or.inr (Or.inl rfl)
      · have erased : Arc (eraseLoops G) u v :=
          (arc_eraseLoops_iff G u v).mpr ⟨heq, edge⟩
        exact (dominates_eraseLoops_iff G root v u).mp (back u v erased hnot)
  · intro ⟨F, subset, acyclic, back⟩
    refine ⟨F, ?_, acyclic, ?_⟩
    · intro u v edge
      have hne : u ≠ v := by
        intro heq
        subst v
        exact acyclic_no_loop acyclic edge
      exact (arc_eraseLoops_iff G u v).mpr ⟨hne, subset u v edge⟩
    · intro u v edge hnot
      have original : Arc G u v := ((arc_eraseLoops_iff G u v).mp edge).2
      exact (dominates_eraseLoops_iff G root v u).mpr
        (back u v original hnot)

theorem hu_every_root_eraseLoops_iff {n : Nat} (G : Adjacency n) :
    (∀ root, HUreducible (Arc (eraseLoops G)) root) ↔
      (∀ root, HUreducible (Arc G) root) := by
  constructor
  · intro h root
    exact (hu_eraseLoops_iff G root).mp (h root)
  · intro h root
    exact (hu_eraseLoops_iff G root).mpr (h root)

end ReducibleFlow.Formal

