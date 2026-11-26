module

public import LNF.JungleFacts
public import Dominator

public section

/-! Path domination is the greatest solution of the dominator equations.
Equations alone can have other solutions, as the finite Review witness shows. -/

set_option autoImplicit false

namespace LNF

open ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Set-valued recurrence, expressed by element membership. -/
noncomputable def DomEquations (E : V → V → Prop) (root : V) (D : V → V → Prop) : Prop := by
  classical
  exact ∀ v d, D v d ↔ if v = root then d = root
    else d = v ∨ ∀ p, E p v → D p d

theorem dominates_at_root_iff (E : V → V → Prop) (root d : V) :
    Dominates E root d root ↔ d = root := by
  constructor
  · intro dom
    rcases dom with same | same | noWalk
    · exact same
    · exact same
    · exact False.elim (noWalk Reach.refl)
  · exact fun same => Or.inl same

theorem dominates_nonroot_recurrence {E : V → V → Prop} {root d v : V}
    (notRoot : v ≠ root) :
    Dominates E root d v ↔ d = v ∨ ∀ p, E p v → Dominates E root d p := by
  constructor
  · intro dom
    by_cases atTarget : d = v
    · exact Or.inl atTarget
    · right
      intro p edge
      by_cases atRoot : d = root
      · exact Or.inl atRoot
      by_cases atPred : d = p
      · exact Or.inr (Or.inl atPred)
      rcases dom with impossible | impossible | noWalk
      · exact False.elim (atRoot impossible)
      · exact False.elim (atTarget impossible)
      · refine Or.inr (Or.inr ?_)
        intro earlier
        exact noWalk (Reach.tail earlier ⟨Ne.symm atPred, Ne.symm atTarget, edge⟩)
  · intro conditions
    rcases conditions with atTarget | preds
    · exact Or.inr (Or.inl atTarget)
    by_cases atRoot : d = root
    · exact Or.inl atRoot
    refine Or.inr (Or.inr ?_)
    intro walk
    cases walk with
    | refl => exact notRoot rfl
    | @tail p q earlier edge =>
      rcases preds p edge.2.2 with impossible | impossible | noWalk
      · exact atRoot impossible
      · exact edge.1 impossible.symm
      · exact noWalk earlier

theorem dominates_satisfies_equations (E : V → V → Prop) (root : V) :
    DomEquations E root (fun v d => Dominates E root d v) := by
  intro v d
  by_cases atRoot : v = root
  · subst v
    simpa using dominates_at_root_iff E root d
  · simpa [atRoot] using
      (dominates_nonroot_recurrence (E := E) (root := root) (d := d) atRoot)

/-- A solution cannot contain a dominator avoided by a real root-to-v walk. -/
theorem equation_solution_avoiding_walk {E : V → V → Prop} {root d : V}
    {D : V → V → Prop} (equations : DomEquations E root D)
    (notRoot : d ≠ root) {v : V}
    (walk : Reach (deleteVertex E d) root v) : ¬ D v d := by
  induction walk with
  | refl =>
    intro member
    have atRoot := (equations root d).mp member
    exact notRoot (by simpa using atRoot)
  | @tail p q earlier edge ih =>
    intro member
    by_cases targetRoot : q = root
    · subst q
      have atRoot := (equations root d).mp member
      exact notRoot (by simpa using atRoot)
    · have recurrence := (equations q d).mp member
      simp only [if_neg targetRoot] at recurrence
      rcases recurrence with atTarget | allPreds
      · exact edge.2.1 atTarget.symm
      · exact ih (allPreds p edge.2.2)

theorem dominates_greatest_solution {E : V → V → Prop} {root : V}
    {D : V → V → Prop} (equations : DomEquations E root D)
    {v d : V} (member : D v d) : Dominates E root d v := by
  by_cases atRoot : d = root
  · exact Or.inl atRoot
  by_cases atTarget : d = v
  · exact Or.inr (Or.inl atTarget)
  refine Or.inr (Or.inr ?_)
  intro walk
  exact equation_solution_avoiding_walk equations atRoot walk member

theorem augmented_dominates_iff_paths (C : Configuration V) (d v : Option V) :
    Dominates (augmented C.edge C.jungle) none d v ↔
      ∀ xs, Path (augmented C.edge C.jungle) none xs v → d ∈ xs ++ [v] :=
  dominates_iff_paths

theorem augmented_dom_equations (C : Configuration V) :
    DomEquations (augmented C.edge C.jungle) none
      (fun v d => Dominates (augmented C.edge C.jungle) none d v) :=
  dominates_satisfies_equations _ _

end LNF
