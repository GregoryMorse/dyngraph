module
public import BipartiteColumnPolynomialCoefficients

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {R : Type u}

open Classical

theorem column_choice_degree_binary (chosen : R → Prop) (r : R) :
    columnChoiceDegree chosen r ≤ 1 := by
  by_cases hit : chosen r <;> simp [columnChoiceDegree, hit]

theorem column_choice_degree_one (chosen : R → Prop) (r : R) :
    columnChoiceDegree chosen r = 1 ↔ chosen r := by
  by_cases hit : chosen r <;> simp [columnChoiceDegree, hit]

theorem column_choice_degree_injective (first second : R → Prop)
    (same : columnChoiceDegree first = columnChoiceDegree second) : first = second := by
  funext r
  apply propext
  rw [← column_choice_degree_one first r, ← column_choice_degree_one second r, same]

theorem column_choice_degree_of_binary (degree : R → Nat) (binary : ∀ r, degree r ≤ 1) :
    columnChoiceDegree (fun r => degree r = 1) = degree := by
  funext r
  unfold columnChoiceDegree
  by_cases one : degree r = 1
  · simp only [one, if_true]
  · rw [if_neg one]
    have bound := binary r
    omega

/-- These are precisely the coefficients of the square-free product
of the linear factors (1+x_r), with the empty choice removed when the
column is mandatory. No numerical specialization is used in the proof. -/
theorem required_column_polynomial_coefficient_formula (rows : FiniteListing R)
    (needed : Prop) (degree : R → Nat) :
    degreePolynomialCoefficient (requiredColumnPolynomial rows needed) degree =
      if (∀ r, degree r ≤ 1) ∧ (needed → ∃ r, degree r = 1) then 1 else 0 := by
  rw [required_column_polynomial_coefficient]
  by_cases feasible : (∀ r, degree r ≤ 1) ∧ (needed → ∃ r, degree r = 1)
  · rw [if_pos feasible]
    let selected : R → Prop := fun r => degree r = 1
    have profile : columnChoiceDegree selected = degree := column_choice_degree_of_binary degree feasible.left
    have flags : (fun chosen : R → Prop =>
        if (needed → ∃ r, chosen r) ∧ columnChoiceDegree chosen = degree then (1 : Int) else 0) =
        (fun chosen => if chosen = selected then 1 else 0) := by
      funext chosen
      have condition : ((needed → ∃ r, chosen r) ∧ columnChoiceDegree chosen = degree) ↔
          chosen = selected := by
        constructor
        · intro hit
          exact column_choice_degree_injective chosen selected (hit.right.trans profile.symm)
        · intro equal
          subst chosen
          exact ⟨feasible.right, profile⟩
      simp only [condition]
    rw [flags]
    exact sum_map_single_integer (predicateCandidates_nodup rows.nodup) selected
      (predicateCandidates_complete rows.elements selected (fun r _ => rows.complete r)) 1
  · rw [if_neg feasible]
    refine (congrArg List.sum (List.map_congr_left ?_)).trans (sum_map_zero_integer _)
    intro chosen _
    apply if_neg
    intro hit
    apply feasible
    constructor
    · intro r
      rw [← hit.right]
      exact column_choice_degree_binary chosen r
    · intro mandatory
      obtain ⟨r, selected⟩ := hit.left mandatory
      exact ⟨r, (congrFun hit.right r).symm.trans ((column_choice_degree_one chosen r).mpr selected)⟩

theorem free_column_polynomial_coefficient (rows : FiniteListing R) (degree : R → Nat) :
    degreePolynomialCoefficient (requiredColumnPolynomial rows False) degree =
      if ∀ r, degree r ≤ 1 then 1 else 0 := by
  rw [required_column_polynomial_coefficient_formula]
  simp only [false_implies, and_true]

theorem mandatory_column_polynomial_coefficient (rows : FiniteListing R) (degree : R → Nat) :
    degreePolynomialCoefficient (requiredColumnPolynomial rows True) degree =
      if (∀ r, degree r ≤ 1) ∧ (∃ r, degree r = 1) then 1 else 0 := by
  rw [required_column_polynomial_coefficient_formula]
  simp only [true_implies]

end ReducibleFlow.Formal

