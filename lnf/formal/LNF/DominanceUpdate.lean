module

import LNF.Dominance
public import LNF.Reachability

public section

/-! An edge returning to a dominator preserves every dominator. The result
is graph-theoretic and does not assume acceptance of an update algorithm. -/

set_option autoImplicit false

namespace LNF

open ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Removing edges cannot destroy an existing domination fact. -/
theorem dominates_edges_subset {E F : V → V → Prop} {root d v : V}
    (subset : ∀ a b, E a b → F a b) (dom : Dominates F root d v) :
    Dominates E root d v := by
  rcases dom with atRoot | atTarget | noWalk
  · exact Or.inl atRoot
  · exact Or.inr (Or.inl atTarget)
  · exact Or.inr (Or.inr (fun walk => noWalk
      (reach_mono (fun _ _ edge => ⟨edge.1, edge.2.1, subset _ _ edge.2.2⟩) walk)))

/-- Inserting an edge to an old dominator leaves the whole dominator relation unchanged. -/
theorem dominates_insert_return_iff (E : V → V → Prop) (root source target : V)
    (returns : Dominates E root target source) (d v : V) :
    Dominates (insertEdge E source target) root d v ↔ Dominates E root d v := by
  constructor
  · exact dominates_edges_subset (fun _ _ edge => Or.inl edge)
  · intro dom
    by_cases atRoot : d = root
    · exact Or.inl atRoot
    by_cases atTarget : d = v
    · exact Or.inr (Or.inl atTarget)
    refine Or.inr (Or.inr ?_)
    intro walk
    have excludes : ∀ {node}, Reach (deleteVertex (insertEdge E source target) d) root node →
        ¬ Dominates E root d node := by
      intro node history
      induction history with
      | refl =>
        intro member
        exact atRoot ((dominates_at_root_iff E root d).mp member)
      | @tail a b _ edge ih =>
        intro member
        by_cases rootTarget : b = root
        · subst b
          exact atRoot ((dominates_at_root_iff E root d).mp member)
        have predecessor : Dominates E root d a := by
          rcases edge.2.2 with old | ⟨sameSource, sameTarget⟩
          · rcases (dominates_nonroot_recurrence rootTarget).mp member with same | predecessors
            · exact False.elim (edge.2.1 same.symm)
            · exact predecessors a old
          · subst a
            subst b
            exact dominates_trans member returns
        exact ih predecessor
    exact excludes walk dom

/-- A predecessor-closed region with a single possible external entry is dominated by that entry. -/
theorem dominates_single_entry_region (E : V → V → Prop) (root head : V) (region : V → Prop)
    (outside : ¬ region root)
    (entries : ∀ a b, E a b → region b → a = head ∨ region a)
    {v : V} (included : region v) : Dominates E root head v := by
  refine Or.inr (Or.inr ?_)
  intro avoiding
  have noMember : ∀ {w}, Reach (deleteVertex E head) root w → ¬ region w := by
    intro w walk
    induction walk with
    | refl => exact outside
    | @tail a b _ edge ih =>
      intro member
      rcases entries a b edge.2.2 member with atHead | previous
      · exact edge.1 atHead
      · exact ih previous
  exact noMember avoiding included


/-- An insertion whose source is already dominated by d preserves every old d-domination fact. -/
theorem dominates_insert_of_dominated_source (E : V → V → Prop) (root source target d v : V)
    (sourceDom : Dominates E root d source) (dom : Dominates E root d v) :
    Dominates (insertEdge E source target) root d v := by
  by_cases atRoot : d = root
  · exact Or.inl atRoot
  by_cases atTarget : d = v
  · exact Or.inr (Or.inl atTarget)
  refine Or.inr (Or.inr ?_)
  intro walk
  have excludes : ∀ {node}, Reach (deleteVertex (insertEdge E source target) d) root node →
      ¬ Dominates E root d node := by
    intro node history
    induction history with
    | refl =>
      intro member
      exact atRoot ((dominates_at_root_iff E root d).mp member)
    | @tail a b _ edge ih =>
      intro member
      rcases edge.2.2 with old | ⟨sameSource, sameTarget⟩
      · by_cases rootTarget : b = root
        · subst b
          exact atRoot ((dominates_at_root_iff E root d).mp member)
        · rcases (dominates_nonroot_recurrence rootTarget).mp member with same | predecessors
          · exact edge.2.1 same.symm
          · exact ih (predecessors a old)
      · subst a
        exact ih sourceDom
  exact excludes walk dom

end LNF
