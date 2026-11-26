module
public import BipartiteDegreePolynomials

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {R : Type u} {T : Type w}

open Classical

theorem bipartite_selection_degree_sum (labels : List T) (chosen : T → Prop) :
    selectionSize labels chosen = (labels.map (fun t => if chosen t then 1 else 0)).sum := by
  induction labels with
  | nil => rfl
  | cons t labels ih =>
    unfold selectionSize at ih
    by_cases hit : chosen t <;> simp [selectionSize, hit, ih, Nat.add_comm]

/-- Exponent in the monomial selected by one column. -/
noncomputable def columnChoiceDegree (chosen : R → Prop) : R → Nat :=
  fun r => if chosen r then 1 else 0

/-- Expanding a product of column factors adds the exponents of the
independently selected column monomials. -/
noncomputable def requiredColumnProductDegree (targets : FiniteListing T)
    (required : T → Prop) (choices : RequiredColumnChoices R T required) : R → Nat :=
  fun r => (targets.elements.map (fun t => columnChoiceDegree (choices t).val r)).sum

noncomputable def requiredColumnPolynomial (rows : FiniteListing R) (needed : Prop) :
    DegreePolynomial R :=
  degreeFamilyPolynomial (requiredColumnChoiceListing rows needed).elements
    (fun chosen => columnChoiceDegree chosen.val)

noncomputable def requiredColumnProductExpansion (rows : FiniteListing R)
    (targets : FiniteListing T) (required : T → Prop) : DegreePolynomial R :=
  degreeFamilyPolynomial (requiredColumnChoicesListing rows targets required).elements
    (requiredColumnProductDegree targets required)

theorem bipartite_column_product_degree (targets : FiniteListing T) (required : T → Prop)
    (edges : RequiredColumns R T required) :
    bipartiteOutDegree targets edges.val =
      requiredColumnProductDegree targets required (matrixToRequiredColumnChoices required edges) := by
  funext r
  exact bipartite_selection_degree_sum targets.elements (edges.val r)

theorem bipartite_required_polynomial_column_expansion (rows : FiniteListing R)
    (targets : FiniteListing T) (required : T → Prop) (degree : R → Nat) :
    degreePolynomialCoefficient (bipartiteRequiredDegreePolynomial rows targets required) degree =
      degreePolynomialCoefficient (requiredColumnProductExpansion rows targets required) degree := by
  rw [bipartiteRequiredDegreePolynomial, requiredColumnProductExpansion,
    degree_family_polynomial_coefficient, degree_family_polynomial_coefficient]
  apply weighted_sum_relabel_integer _ _ (requiredColumnChoicesLabels required) _ _
  intro edges
  rw [bipartite_column_product_degree]
  rfl

theorem required_column_product_coefficient_count (rows : FiniteListing R)
    (targets : FiniteListing T) (required : T → Prop) (degree : R → Nat) :
    degreePolynomialCoefficient (requiredColumnProductExpansion rows targets required) degree =
      (finiteCardinality ⟨subtypeListing (requiredColumnsListing rows targets required)
        (fun edges => bipartiteOutDegree targets edges.val = degree)⟩ : Int) := by
  rw [← bipartite_required_polynomial_column_expansion,
    bipartiteRequiredDegreePolynomial, degree_family_polynomial_coefficient_count]

theorem required_column_product_coefficient_nonnegative (rows : FiniteListing R)
    (targets : FiniteListing T) (required : T → Prop) (degree : R → Nat) :
    0 ≤ degreePolynomialCoefficient (requiredColumnProductExpansion rows targets required) degree := by
  rw [required_column_product_coefficient_count]
  exact Int.natCast_nonneg _

theorem required_column_polynomial_coefficient (rows : FiniteListing R) (needed : Prop)
    (degree : R → Nat) :
    degreePolynomialCoefficient (requiredColumnPolynomial rows needed) degree =
      ((predicateCandidates rows.elements).map (fun chosen =>
        if (needed → ∃ r, chosen r) ∧ columnChoiceDegree chosen = degree then (1 : Int) else 0)).sum := by
  rw [requiredColumnPolynomial, degree_family_polynomial_coefficient]
  unfold requiredColumnChoiceListing
  have filtered := weighted_subtype_sum_integer (predicateListing rows.elements rows.complete)
    (fun chosen => needed → ∃ r, chosen r)
    (fun chosen => if columnChoiceDegree chosen = degree then (1 : Int) else 0)
  refine filtered.trans ?_
  have listing : (predicateListing rows.elements rows.complete).elements = predicateCandidates rows.elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup rows.nodup)
  rw [listing]
  apply congrArg List.sum
  apply List.map_congr_left
  intro chosen _
  by_cases requiredHit : needed → ∃ r, chosen r <;>
    by_cases same : columnChoiceDegree chosen = degree <;> simp [requiredHit, same]

theorem required_column_polynomial_binary_exponents (rows : FiniteListing R) (needed : Prop)
    (degree : R → Nat) (r : R) (large : 1 < degree r) :
    degreePolynomialCoefficient (requiredColumnPolynomial rows needed) degree = 0 := by
  rw [required_column_polynomial_coefficient]
  refine (congrArg List.sum (List.map_congr_left ?_)).trans (sum_map_zero_integer _)
  intro chosen _
  apply if_neg
  intro conditions
  have key := congrFun conditions.right r
  unfold columnChoiceDegree at key
  by_cases selected : chosen r <;> simp only [selected, if_true, if_false] at key <;> omega

end ReducibleFlow.Formal

