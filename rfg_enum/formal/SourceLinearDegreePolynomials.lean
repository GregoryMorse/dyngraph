module
public import DegreePolynomialCoefficientCongruence
public import FocusRootBit

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {R : Type u}

open Classical

noncomputable def degreeSourceLinearFactor (r : R) : DegreePolynomial R :=
  [(fun _ => 0, 1), (fun other => if other = r then 1 else 0, 1)]

noncomputable def sourceLinearDegreePolynomial (rows : FiniteListing R) : DegreePolynomial R :=
  degreePolynomialProduct (rows.elements.map degreeSourceLinearFactor)

noncomputable def degreeBooleanPredicateLabels : LabelIso (R → Bool) (R → Prop) where
  forward := fun values r => values r = true
  backward := fun chosen r => decide (chosen r)
  left_inverse := by
    intro values
    funext r
    cases shape : values r <;> simp [shape]
  right_inverse := by
    intro chosen
    funext r
    exact propext (by simp)

theorem source_boolean_degree_sum (rows : FiniteListing R) (values : R → Bool) :
    (fun other => (rows.elements.map (fun r => if values r = true ∧ other = r then 1 else 0)).sum) =
      columnChoiceDegree (fun r => values r = true) := by
  funext other
  have factors : (fun r : R => if values r = true ∧ other = r then (1 : Nat) else 0) =
      (fun r => if r = other then (if values other = true then 1 else 0) else 0) := by
    funext r
    by_cases same : r = other
    · subst r; simp
    · have different : other ≠ r := Ne.symm same
      simp [same, different]
  rw [factors, sum_map_single_weight rows.nodup other (rows.complete other)]
  by_cases bit : values other = true <;> simp [columnChoiceDegree, bit]

theorem source_linear_polynomial_boolean_expansion (rows : FiniteListing R) :
    sourceLinearDegreePolynomial rows =
      degreeFamilyPolynomial (generalPiListing rows (fun _ => boolListing)).elements
        (fun values => columnChoiceDegree (fun r => values r = true)) := by
  have expansion := degree_polynomial_product_general_pi rows (fun _ => boolListing)
    (fun r b other => if b = true ∧ other = r then 1 else 0) (fun _ _ => (1 : Int))
  have factors : (rows.elements.map (fun r => degreeSignedFamilyPolynomial boolListing.elements
      (fun b other => if b = true ∧ other = r then 1 else 0) (fun _ => (1 : Int)))) =
      rows.elements.map degreeSourceLinearFactor := by
    apply List.map_congr_left
    intro r _
    simp [degreeSignedFamilyPolynomial, boolListing, degreeSourceLinearFactor]
  rw [factors] at expansion
  refine expansion.trans ?_
  unfold degreeSignedFamilyPolynomial degreeFamilyPolynomial
  apply List.map_congr_left
  intro values _
  apply Prod.ext
  · exact source_boolean_degree_sum rows values
  · exact bipartite_integer_product_ones rows.elements

theorem source_linear_polynomial_free_column_coefficient (rows : FiniteListing R) (degree : R → Nat) :
    degreePolynomialCoefficient (sourceLinearDegreePolynomial rows) degree =
      degreePolynomialCoefficient (requiredColumnPolynomial rows False) degree := by
  rw [source_linear_polynomial_boolean_expansion, degree_family_polynomial_coefficient,
    required_column_polynomial_coefficient]
  simp only [false_implies, true_and]
  have listing : (predicateListing rows.elements rows.complete).elements = predicateCandidates rows.elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup rows.nodup)
  rw [← listing]
  apply weighted_sum_relabel_integer _ _ degreeBooleanPredicateLabels _ _
  intro values
  rfl

end ReducibleFlow.Formal

