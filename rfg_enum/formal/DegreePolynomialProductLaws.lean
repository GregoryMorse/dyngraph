module
public import DegreePolynomialProducts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {R : Type u}

theorem degree_monomial_product_one_right (term : (R → Nat) × Int) :
    degreeMonomialProduct term (fun _ => 0, 1) = term := by
  apply Prod.ext
  · funext r; exact Nat.add_zero _
  · exact Int.mul_one _

theorem degree_monomial_product_one_left (term : (R → Nat) × Int) :
    degreeMonomialProduct (fun _ => 0, 1) term = term := by
  apply Prod.ext
  · funext r; exact Nat.zero_add _
  · exact Int.one_mul _

theorem degree_monomial_product_assoc (first second third : (R → Nat) × Int) :
    degreeMonomialProduct (degreeMonomialProduct first second) third =
      degreeMonomialProduct first (degreeMonomialProduct second third) := by
  apply Prod.ext
  · funext r; exact Nat.add_assoc _ _ _
  · exact Int.mul_assoc _ _ _

theorem degree_polynomial_multiply_one_right (polynomial : DegreePolynomial R) :
    degreePolynomialMultiply polynomial (degreePolynomialOne R) = polynomial := by
  simp only [degreePolynomialMultiply, degreePolynomialOne, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, degree_monomial_product_one_right]
  exact List.map_id polynomial

theorem degree_polynomial_multiply_one_left (polynomial : DegreePolynomial R) :
    degreePolynomialMultiply (degreePolynomialOne R) polynomial = polynomial := by
  induction polynomial with
  | nil => rfl
  | cons term polynomial ih =>
    simp only [degreePolynomialMultiply, degreePolynomialOne, List.flatMap_cons, List.map_cons,
      List.map_nil, degree_monomial_product_one_left, List.singleton_append] at *
    rw [ih]

theorem degree_polynomial_multiply_assoc (first second third : DegreePolynomial R) :
    degreePolynomialMultiply (degreePolynomialMultiply first second) third =
      degreePolynomialMultiply first (degreePolynomialMultiply second third) := by
  unfold degreePolynomialMultiply
  rw [List.flatMap_assoc]
  apply congrArg (fun row => third.flatMap row)
  funext right
  rw [List.map_flatMap, List.flatMap_map]
  apply congrArg (fun row => second.flatMap row)
  funext middle
  rw [List.map_map]
  apply List.map_congr_left
  intro left _
  exact degree_monomial_product_assoc left middle right

theorem degree_polynomial_product_append (first second : List (DegreePolynomial R)) :
    degreePolynomialProduct (first ++ second) =
      degreePolynomialMultiply (degreePolynomialProduct first) (degreePolynomialProduct second) := by
  induction first with
  | nil => exact (degree_polynomial_multiply_one_left _).symm
  | cons polynomial first ih =>
    simp only [List.cons_append, degreePolynomialProduct, ih, degree_polynomial_multiply_assoc]

end ReducibleFlow.Formal

