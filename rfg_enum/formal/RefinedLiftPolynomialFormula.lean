module
public import SourceLinearDegreePolynomials

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {R : Type u} {F : Type w} {M : Type q}

open Classical

theorem mandatory_column_polynomial_subtract_empty (rows : FiniteListing R) (degree : R → Nat) :
    degreePolynomialCoefficient (requiredColumnPolynomial rows True) degree =
      degreePolynomialCoefficient (degreePolynomialSubtractOne (requiredColumnPolynomial rows False)) degree := by
  rw [mandatory_column_polynomial_coefficient, degree_polynomial_coefficient_subtract_one,
    free_column_polynomial_coefficient]
  by_cases binary : ∀ r, degree r ≤ 1
  · by_cases nonempty : ∃ r, degree r = 1
    · have nonzero : ¬ (fun _ : R => 0) = degree := by
        intro same
        obtain ⟨r, one⟩ := nonempty
        have atRow := congrFun same r
        omega
      simp [binary, nonempty, nonzero]
    · have zero : (fun _ : R => 0) = degree := by
        funext r
        have bound := binary r
        have notOne : degree r ≠ 1 := fun one => nonempty ⟨r, one⟩
        omega
      simp [binary, nonempty, zero]
  · have nonzero : ¬ (fun _ : R => 0) = degree := by
      intro same
      apply binary
      intro r
      rw [← same]
      change (0 : Nat) ≤ 1
      omega
    simp [binary, nonzero]

theorem source_linear_polynomial_mandatory_column_coefficient (rows : FiniteListing R) (degree : R → Nat) :
    degreePolynomialCoefficient (degreePolynomialSubtractOne (sourceLinearDegreePolynomial rows)) degree =
      degreePolynomialCoefficient (requiredColumnPolynomial rows True) degree := by
  rw [mandatory_column_polynomial_subtract_empty, degree_polynomial_coefficient_subtract_one,
    degree_polynomial_coefficient_subtract_one, source_linear_polynomial_free_column_coefficient]

/-- Literal formal-polynomial version of the displayed refined-lift
formula: an alternating source-set sum of P(Z)^a (P(Z)-1)^b.
The zero extension embeds precisely the selected source variables. -/
noncomputable def displayedRefinedLiftPolynomial (rows : FiniteListing R)
    (free : FiniteListing F) (mandatory : FiniteListing M) : DegreePolynomial R :=
  degreePolynomialSum ((predicateCandidates rows.elements).map (fun selected =>
    degreePolynomialScale (AlternatingSign (rows.elements.length - selectionSize rows.elements selected))
      (degreePolynomialMapProfile (allowedSourceDegreeExtend selected) (degreePolynomialMultiply
        (degreePolynomialPower (sourceLinearDegreePolynomial (subtypeListing rows selected)) free.elements.length)
        (degreePolynomialPower (degreePolynomialSubtractOne
          (sourceLinearDegreePolynomial (subtypeListing rows selected))) mandatory.elements.length)))))

theorem displayed_refined_lift_polynomial_coefficient_count (rows : FiniteListing R)
    (free : FiniteListing F) (mandatory : FiniteListing M) (degree : R → Nat) :
    degreePolynomialCoefficient (displayedRefinedLiftPolynomial rows free mandatory) degree =
      (BipartiteCoverageDegreeCount rows free mandatory degree : Int) := by
  rw [← bipartite_factored_polynomial_coefficient_count]
  unfold displayedRefinedLiftPolynomial bipartiteFactoredDegreePolynomial
  rw [degree_polynomial_coefficient_sum, degree_polynomial_coefficient_sum,
    List.map_map, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  simp only [Function.comp_def, degree_polynomial_coefficient_scale]
  apply congrArg (fun count => AlternatingSign
    (rows.elements.length - selectionSize rows.elements selected) * count)
  apply degree_polynomial_map_profile_coefficient_congr _ (allowed_source_degree_extend_injective selected)
  apply degree_polynomial_multiply_coefficient_congr
  · exact degree_polynomial_power_coefficient_congr _ _
      (source_linear_polynomial_free_column_coefficient (subtypeListing rows selected)) _
  · exact degree_polynomial_power_coefficient_congr _ _
      (source_linear_polynomial_mandatory_column_coefficient (subtypeListing rows selected)) _

theorem displayed_refined_lift_polynomial_coefficient_nonnegative (rows : FiniteListing R)
    (free : FiniteListing F) (mandatory : FiniteListing M) (degree : R → Nat) :
    0 ≤ degreePolynomialCoefficient (displayedRefinedLiftPolynomial rows free mandatory) degree := by
  rw [displayed_refined_lift_polynomial_coefficient_count]
  exact Int.natCast_nonneg _

theorem displayed_refined_lift_polynomial_coefficient_above_bound (rows : FiniteListing R)
    (free : FiniteListing F) (mandatory : FiniteListing M) (degree : R → Nat) (r : R)
    (large : (sumListing free mandatory).elements.length < degree r) :
    degreePolynomialCoefficient (displayedRefinedLiftPolynomial rows free mandatory) degree = 0 := by
  rw [displayed_refined_lift_polynomial_coefficient_count,
    bipartite_coverage_degree_above_bound rows free mandatory degree r large]
  rfl

end ReducibleFlow.Formal

