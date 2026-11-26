module
public import BipartiteAllowedDegreePolynomials

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {R : Type u}

open Classical

theorem degree_polynomial_shift_coefficient (polynomial : DegreePolynomial R)
    (offset degree : R → Nat) :
    (polynomial.map (fun term => if (fun r => term.fst r + offset r) = degree then term.snd else 0)).sum =
      if ∀ r, offset r ≤ degree r then
        degreePolynomialCoefficient polynomial (fun r => degree r - offset r) else 0 := by
  by_cases bounded : ∀ r, offset r ≤ degree r
  · rw [if_pos bounded]
    unfold degreePolynomialCoefficient
    apply congrArg List.sum
    apply List.map_congr_left
    intro term _
    have flags : ((fun r => term.fst r + offset r) = degree) ↔
        term.fst = (fun r => degree r - offset r) := by
      constructor
      · intro equal
        funext r
        have atRow := congrFun equal r
        omega
      · intro equal
        funext r
        have atRow := congrFun equal r
        have bound := bounded r
        omega
    simp only [flags]
  · rw [if_neg bounded]
    refine (congrArg List.sum (List.map_congr_left ?_)).trans (sum_map_zero_integer polynomial)
    intro term _
    apply if_neg
    intro equal
    apply bounded
    intro r
    have atRow := congrFun equal r
    omega

theorem degree_polynomial_coefficient_multiply_shift (first second : DegreePolynomial R) (degree : R → Nat) :
    degreePolynomialCoefficient (degreePolynomialMultiply first second) degree =
      (second.map (fun right => (if ∀ r, right.fst r ≤ degree r then
        degreePolynomialCoefficient first (fun r => degree r - right.fst r) else 0) * right.snd)).sum := by
  rw [degree_polynomial_coefficient_multiply]
  apply congrArg List.sum
  apply List.map_congr_left
  intro right _
  have factors : (fun left : (R → Nat) × Int =>
      if (fun r => left.fst r + right.fst r) = degree then left.snd * right.snd else 0) =
      (fun left => (if (fun r => left.fst r + right.fst r) = degree then left.snd else 0) * right.snd) := by
    funext left
    by_cases same : (fun r => left.fst r + right.fst r) = degree <;> simp [same]
  rw [factors, sum_map_mul_right_integer, degree_polynomial_shift_coefficient]

theorem degree_polynomial_multiply_coefficient_congr_left (first second other : DegreePolynomial R)
    (same : ∀ degree, degreePolynomialCoefficient first degree = degreePolynomialCoefficient second degree)
    (degree : R → Nat) :
    degreePolynomialCoefficient (degreePolynomialMultiply first other) degree =
      degreePolynomialCoefficient (degreePolynomialMultiply second other) degree := by
  rw [degree_polynomial_coefficient_multiply_shift, degree_polynomial_coefficient_multiply_shift]
  apply congrArg List.sum
  apply List.map_congr_left
  intro right _
  rw [same]

theorem degree_polynomial_multiply_coefficient_comm (first second : DegreePolynomial R) (degree : R → Nat) :
    degreePolynomialCoefficient (degreePolynomialMultiply first second) degree =
      degreePolynomialCoefficient (degreePolynomialMultiply second first) degree := by
  rw [degree_polynomial_coefficient_multiply, degree_polynomial_coefficient_multiply,
    sum_map_exchange_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro left _
  apply congrArg List.sum
  apply List.map_congr_left
  intro right _
  have add : (fun r => left.fst r + right.fst r) = (fun r => right.fst r + left.fst r) :=
    funext (fun r => Nat.add_comm _ _)
  rw [add, Int.mul_comm]

theorem degree_polynomial_multiply_coefficient_congr_right (other first second : DegreePolynomial R)
    (same : ∀ degree, degreePolynomialCoefficient first degree = degreePolynomialCoefficient second degree)
    (degree : R → Nat) :
    degreePolynomialCoefficient (degreePolynomialMultiply other first) degree =
      degreePolynomialCoefficient (degreePolynomialMultiply other second) degree := by
  rw [degree_polynomial_multiply_coefficient_comm other first,
    degree_polynomial_multiply_coefficient_comm other second]
  exact degree_polynomial_multiply_coefficient_congr_left first second other same degree

theorem degree_polynomial_multiply_coefficient_congr (first first' second second' : DegreePolynomial R)
    (left : ∀ degree, degreePolynomialCoefficient first degree = degreePolynomialCoefficient first' degree)
    (right : ∀ degree, degreePolynomialCoefficient second degree = degreePolynomialCoefficient second' degree)
    (degree : R → Nat) :
    degreePolynomialCoefficient (degreePolynomialMultiply first second) degree =
      degreePolynomialCoefficient (degreePolynomialMultiply first' second') degree :=
  (degree_polynomial_multiply_coefficient_congr_left first first' second left degree).trans
    (degree_polynomial_multiply_coefficient_congr_right first' second second' right degree)

theorem degree_polynomial_power_coefficient_congr (first second : DegreePolynomial R)
    (same : ∀ degree, degreePolynomialCoefficient first degree = degreePolynomialCoefficient second degree)
    (n : Nat) : ∀ degree, degreePolynomialCoefficient (degreePolynomialPower first n) degree =
      degreePolynomialCoefficient (degreePolynomialPower second n) degree := by
  induction n with
  | zero => intro degree; rfl
  | succ n ih =>
    intro degree
    rw [degreePolynomialPower, degreePolynomialPower]
    exact degree_polynomial_multiply_coefficient_congr first second _ _ same ih degree

theorem degree_polynomial_coefficient_append (first second : DegreePolynomial R) (degree : R → Nat) :
    degreePolynomialCoefficient (first ++ second) degree =
      degreePolynomialCoefficient first degree + degreePolynomialCoefficient second degree := by
  unfold degreePolynomialCoefficient
  rw [List.map_append, List.sum_append]

theorem degree_polynomial_coefficient_one (degree : R → Nat) :
    degreePolynomialCoefficient (degreePolynomialOne R) degree = if (fun _ => 0) = degree then 1 else 0 := by
  simp only [degreePolynomialCoefficient, degreePolynomialOne, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Int.add_zero]

def degreePolynomialSubtractOne (polynomial : DegreePolynomial R) : DegreePolynomial R :=
  polynomial ++ degreePolynomialScale (-1) (degreePolynomialOne R)

theorem degree_polynomial_coefficient_subtract_one (polynomial : DegreePolynomial R) (degree : R → Nat) :
    degreePolynomialCoefficient (degreePolynomialSubtractOne polynomial) degree =
      degreePolynomialCoefficient polynomial degree - (if (fun _ => 0) = degree then 1 else 0) := by
  rw [degreePolynomialSubtractOne, degree_polynomial_coefficient_append,
    degree_polynomial_coefficient_scale, degree_polynomial_coefficient_one]
  omega

end ReducibleFlow.Formal

