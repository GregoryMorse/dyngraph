module

public import LNF.Closure

public section

/-! Exact residual predecessor closure. Suppressing an already absorbed
predecessor-closed set computes the full closure minus that set. For an
old least closure, adding seeds therefore requires only the new unabsorbed
seeds. These are algebraic foundations for actual collector body deltas. -/

set_option autoImplicit false

namespace LNF

universe u
variable {V : Type u}

/-- The absorbed set must be closed under the same predecessor relation. -/
theorem closure_residual_iff (edge : V → V → Prop) (seeds absorbed : V → Prop)
    (closed : ∀ w v, absorbed v → edge w v → absorbed w) (v : V) :
    PredClosure (fun w p => edge w p ∧ ¬ absorbed w) (fun w => seeds w ∧ ¬ absorbed w) v ↔
      PredClosure edge seeds v ∧ ¬ absorbed v := by
  constructor
  · intro residual
    induction residual with
    | seed selected => exact ⟨PredClosure.seed selected.1, selected.2⟩
    | pred link _ ih => exact ⟨PredClosure.pred link.1 ih.1, link.2⟩
  · rintro ⟨full, outside⟩
    revert outside
    induction full with
    | seed selected =>
      intro outside
      exact PredClosure.seed ⟨selected, outside⟩
    | @pred w p link previous ih =>
      intro outside
      have previousOutside : ¬ absorbed p := fun inside => outside (closed w p inside link)
      exact PredClosure.pred ⟨link, outside⟩ (ih previousOutside)

theorem closure_residual_union (edge : V → V → Prop) (seeds absorbed : V → Prop)
    (closed : ∀ w v, absorbed v → edge w v → absorbed w)
    (inside : ∀ v, absorbed v → PredClosure edge seeds v) (v : V) :
    PredClosure edge seeds v ↔ absorbed v ∨
      PredClosure (fun w p => edge w p ∧ ¬ absorbed w) (fun w => seeds w ∧ ¬ absorbed w) v := by
  classical
  constructor
  · intro member
    by_cases already : absorbed v
    · exact Or.inl already
    · exact Or.inr ((closure_residual_iff edge seeds absorbed closed v).mpr ⟨member, already⟩)
  · rintro (already | residual)
    · exact inside v already
    · exact ((closure_residual_iff edge seeds absorbed closed v).mp residual).1

/-- Old seed work is removed without omitting any newly reached vertex. -/
theorem closure_residual_added_seeds (edge : V → V → Prop) (old extra : V → Prop) (v : V) :
    PredClosure (fun w p => edge w p ∧ ¬ PredClosure edge old w)
      (fun w => extra w ∧ ¬ PredClosure edge old w) v ↔
      PredClosure edge (fun w => old w ∨ extra w) v ∧ ¬ PredClosure edge old v := by
  have closed : ∀ w p, PredClosure edge old p → edge w p → PredClosure edge old w :=
    fun _ _ previous link => PredClosure.pred link previous
  have generic := closure_residual_iff edge (fun w => old w ∨ extra w) (PredClosure edge old) closed v
  constructor
  · intro residual
    apply generic.mp
    apply closure_least (P := fun w => PredClosure (fun a b => edge a b ∧ ¬ PredClosure edge old a)
      (fun a => (old a ∨ extra a) ∧ ¬ PredClosure edge old a) w) ?_ ?_ residual
    · intro w selected
      exact PredClosure.seed ⟨Or.inr selected.1, selected.2⟩
    · intro w p link previous
      exact PredClosure.pred link previous
  · intro full
    have residual := generic.mpr full
    apply closure_least (P := fun w => PredClosure (fun a b => edge a b ∧ ¬ PredClosure edge old a)
      (fun a => extra a ∧ ¬ PredClosure edge old a) w) ?_ ?_ residual
    · intro w selected
      rcases selected.1 with oldSeed | extraSeed
      · exact False.elim (selected.2 (PredClosure.seed oldSeed))
      · exact PredClosure.seed ⟨extraSeed, selected.2⟩
    · intro w p link previous
      exact PredClosure.pred link previous

end LNF
