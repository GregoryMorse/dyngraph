module
public import BipartiteTargetDegreePolynomials
public import MarkedCoverMonopoly

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {R : Type u} {T : Type w}

open Classical

def TargetColumnProfileSupport (t : T) (degree : T → Nat) : Prop :=
  ∀ other, other ≠ t → degree other = 0

theorem target_column_choice_degree_iff (rows : FiniteListing R) (t : T)
    (chosen : R → Prop) (degree : T → Nat) :
    targetColumnChoiceDegree rows t chosen = degree ↔
      TargetColumnProfileSupport t degree ∧ selectionSize rows.elements chosen = degree t := by
  constructor
  · intro same
    constructor
    · intro other different
      have key := congrFun same other
      simp only [targetColumnChoiceDegree, if_neg different] at key
      exact key.symm
    · have key := congrFun same t
      simpa [targetColumnChoiceDegree] using key
  · rintro ⟨support, count⟩
    funext other
    by_cases same : other = t
    · subst other; simpa [targetColumnChoiceDegree] using count
    · simp [targetColumnChoiceDegree, same, support other same]

theorem target_column_selection_positive (rows : FiniteListing R) (chosen : R → Prop) :
    0 < selectionSize rows.elements chosen ↔ ∃ r, chosen r := by
  constructor
  · intro positive
    apply Classical.byContradiction
    intro absent
    have zero := (selection_size_zero_iff_absent rows chosen).mpr (fun r hit => absent ⟨r, hit⟩)
    omega
  · rintro ⟨r, hit⟩
    have nonzero : selectionSize rows.elements chosen ≠ 0 := by
      intro zero
      exact (selection_size_zero_iff_absent rows chosen).mp zero r hit
    omega

theorem required_target_column_indicator_coefficient (rows : FiniteListing R) (t : T)
    (needed : Prop) (degree : T → Nat) :
    degreePolynomialCoefficient (requiredTargetColumnPolynomial rows t needed) degree =
      ((predicateListing rows.elements rows.complete).elements.map (fun chosen =>
        if (needed → ∃ r, chosen r) ∧ targetColumnChoiceDegree rows t chosen = degree
        then (1 : Int) else 0)).sum := by
  rw [requiredTargetColumnPolynomial, degree_family_polynomial_coefficient]
  have filtered := weighted_subtype_sum_integer (predicateListing rows.elements rows.complete)
    (fun chosen => needed → ∃ r, chosen r)
    (fun chosen => if targetColumnChoiceDegree rows t chosen = degree then (1 : Int) else 0)
  refine filtered.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro chosen _
  by_cases requiredHit : needed → ∃ r, chosen r <;>
    by_cases same : targetColumnChoiceDegree rows t chosen = degree <;> simp [requiredHit, same]

/-- A pass-through child can shoot any j of the v target slots; a
settled child must shoot at least one. The count is exactly binomial,
with every forbidden off-column exponent zero. -/
theorem required_target_column_binomial_coefficient (rows : FiniteListing R) (t : T)
    (needed : Prop) (degree : T → Nat) :
    degreePolynomialCoefficient (requiredTargetColumnPolynomial rows t needed) degree =
      if TargetColumnProfileSupport t degree ∧ (needed → 0 < degree t)
      then (Binomial rows.elements.length (degree t) : Int) else 0 := by
  rw [required_target_column_indicator_coefficient]
  by_cases feasible : TargetColumnProfileSupport t degree ∧ (needed → 0 < degree t)
  · rw [if_pos feasible]
    have condition : ∀ chosen : R → Prop,
        ((needed → ∃ r, chosen r) ∧ targetColumnChoiceDegree rows t chosen = degree) ↔
          selectionSize rows.elements chosen = degree t := by
      intro chosen
      constructor
      · intro hit
        exact ((target_column_choice_degree_iff rows t chosen degree).mp hit.right).right
      · intro count
        refine ⟨fun required => (target_column_selection_positive rows chosen).mp ?_,
          (target_column_choice_degree_iff rows t chosen degree).mpr ⟨feasible.left, count⟩⟩
        rw [count]
        exact feasible.right required
    have flags : (fun chosen : R → Prop =>
        if (needed → ∃ r, chosen r) ∧ targetColumnChoiceDegree rows t chosen = degree then (1 : Int) else 0) =
        (fun chosen => if selectionSize rows.elements chosen = degree t then 1 else 0) := by
      funext chosen
      simp only [condition]
    rw [flags, finite_listing_indicator_count_integer]
    change (finiteCardinality ⟨subsetSizeListing rows (degree t)⟩ : Int) = _
    rw [finite_subset_size_count]
  · rw [if_neg feasible]
    refine (congrArg List.sum (List.map_congr_left ?_)).trans (sum_map_zero_integer _)
    intro chosen _
    apply if_neg
    rintro ⟨hit, key⟩
    obtain ⟨support, count⟩ := (target_column_choice_degree_iff rows t chosen degree).mp key
    apply feasible
    refine ⟨support, fun required => ?_⟩
    have positive := (target_column_selection_positive rows chosen).mpr (hit required)
    omega

theorem free_target_column_binomial_coefficient (rows : FiniteListing R) (t : T) (degree : T → Nat) :
    degreePolynomialCoefficient (requiredTargetColumnPolynomial rows t False) degree =
      if TargetColumnProfileSupport t degree then (Binomial rows.elements.length (degree t) : Int) else 0 := by
  rw [required_target_column_binomial_coefficient]
  simp only [false_implies, and_true]

theorem mandatory_target_column_binomial_coefficient (rows : FiniteListing R) (t : T) (degree : T → Nat) :
    degreePolynomialCoefficient (requiredTargetColumnPolynomial rows t True) degree =
      if TargetColumnProfileSupport t degree ∧ 0 < degree t
      then (Binomial rows.elements.length (degree t) : Int) else 0 := by
  rw [required_target_column_binomial_coefficient]
  simp only [true_implies]

theorem target_column_empty_degree (rows : FiniteListing R) (t : T) (chosen : R → Prop) :
    targetColumnChoiceDegree rows t chosen = (fun _ => 0) ↔ ∀ r, ¬ chosen r := by
  rw [target_column_choice_degree_iff, selection_size_zero_iff_absent]
  simp [TargetColumnProfileSupport]

end ReducibleFlow.Formal

