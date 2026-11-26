module
public import DegreePolynomialProductLaws

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {R : Type u} {T : Type w} {F : Type w} {M : Type q}

open Classical

theorem required_column_product_expansion_polynomial (rows : FiniteListing R)
    (targets : FiniteListing T) (required : T → Prop) :
    degreePolynomialProduct (targets.elements.map (fun t => requiredColumnPolynomial rows (required t))) =
      requiredColumnProductExpansion rows targets required := by
  have expansion := degree_polynomial_product_general_pi targets
    (fun t => requiredColumnChoiceListing rows (required t))
    (fun _ chosen => columnChoiceDegree chosen.val) (fun _ _ => (1 : Int))
  refine expansion.trans ?_
  unfold degreeSignedFamilyPolynomial requiredColumnProductExpansion degreeFamilyPolynomial
  change ((requiredColumnChoicesListing rows targets required).elements.map (fun choices =>
    ((fun r => (targets.elements.map (fun t => columnChoiceDegree (choices t).val r)).sum),
      (targets.elements.map (fun _ => (1 : Int))).prod))) = _
  apply List.map_congr_left
  intro choices _
  apply Prod.ext
  · rfl
  · exact bipartite_integer_product_ones targets.elements

theorem bipartite_required_polynomial_product_coefficient (rows : FiniteListing R)
    (targets : FiniteListing T) (required : T → Prop) (degree : R → Nat) :
    degreePolynomialCoefficient (bipartiteRequiredDegreePolynomial rows targets required) degree =
      degreePolynomialCoefficient (degreePolynomialProduct
        (targets.elements.map (fun t => requiredColumnPolynomial rows (required t)))) degree := by
  rw [required_column_product_expansion_polynomial, bipartite_required_polynomial_column_expansion]

theorem mandatory_column_polynomial_product (rows : FiniteListing R) (free : FiniteListing F)
    (mandatory : FiniteListing M) :
    degreePolynomialProduct ((sumListing free mandatory).elements.map (fun t =>
      requiredColumnPolynomial rows (MandatoryTarget t))) =
      degreePolynomialMultiply (degreePolynomialPower (requiredColumnPolynomial rows False) free.elements.length)
        (degreePolynomialPower (requiredColumnPolynomial rows True) mandatory.elements.length) := by
  change degreePolynomialProduct ((free.elements.map Sum.inl ++ mandatory.elements.map Sum.inr).map
    (fun t => requiredColumnPolynomial rows (MandatoryTarget t))) = _
  rw [List.map_append, degree_polynomial_product_append, List.map_map, List.map_map]
  simp only [Function.comp_def, MandatoryTarget]
  rw [degree_polynomial_product_constant, degree_polynomial_product_constant]

theorem bipartite_mandatory_polynomial_powers_coefficient (rows : FiniteListing R)
    (free : FiniteListing F) (mandatory : FiniteListing M) (degree : R → Nat) :
    degreePolynomialCoefficient
      (bipartiteRequiredDegreePolynomial rows (sumListing free mandatory) MandatoryTarget) degree =
      degreePolynomialCoefficient (degreePolynomialMultiply
        (degreePolynomialPower (requiredColumnPolynomial rows False) free.elements.length)
        (degreePolynomialPower (requiredColumnPolynomial rows True) mandatory.elements.length)) degree := by
  rw [bipartite_required_polynomial_product_coefficient, mandatory_column_polynomial_product]

end ReducibleFlow.Formal

