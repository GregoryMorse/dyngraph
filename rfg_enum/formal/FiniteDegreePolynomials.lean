module
public import BipartiteAllowedRowsWeights

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {R : Type u} {A : Type w}

open Classical

/-- A finite signed monomial expansion. Equal exponents may occur more than
once; coefficient extraction combines them rather than discarding them. -/
abbrev DegreePolynomial (R : Type u) := List ((R → Nat) × Int)

noncomputable def degreePolynomialCoefficient (polynomial : DegreePolynomial R)
    (degree : R → Nat) : Int :=
  (polynomial.map (fun term => if term.fst = degree then term.snd else 0)).sum

def degreePolynomialScale (scalar : Int) (polynomial : DegreePolynomial R) : DegreePolynomial R :=
  polynomial.map (fun term => (term.fst, scalar * term.snd))

def degreePolynomialSum (polynomials : List (DegreePolynomial R)) : DegreePolynomial R :=
  polynomials.flatMap id

def degreeFamilyPolynomial (labels : List A) (degree : A → R → Nat) : DegreePolynomial R :=
  labels.map (fun a => (degree a, 1))

theorem degree_polynomial_coefficient_scale (scalar : Int) (polynomial : DegreePolynomial R)
    (degree : R → Nat) :
    degreePolynomialCoefficient (degreePolynomialScale scalar polynomial) degree =
      scalar * degreePolynomialCoefficient polynomial degree := by
  unfold degreePolynomialCoefficient degreePolynomialScale
  rw [List.map_map]
  have entries : (fun term : (R → Nat) × Int =>
      if term.fst = degree then scalar * term.snd else 0) =
      (fun term => scalar * (if term.fst = degree then term.snd else 0)) := by
    funext term
    by_cases same : term.fst = degree <;> simp [same]
  change (polynomial.map (fun term => if term.fst = degree then scalar * term.snd else 0)).sum = _
  rw [entries, sum_map_mul_left_integer]

theorem degree_polynomial_coefficient_sum (polynomials : List (DegreePolynomial R))
    (degree : R → Nat) :
    degreePolynomialCoefficient (degreePolynomialSum polynomials) degree =
      (polynomials.map (fun polynomial => degreePolynomialCoefficient polynomial degree)).sum := by
  exact flat_map_weight_sum_integer polynomials id _

theorem degree_family_polynomial_coefficient (labels : List A) (profile : A → R → Nat)
    (degree : R → Nat) :
    degreePolynomialCoefficient (degreeFamilyPolynomial labels profile) degree =
      (labels.map (fun a => if profile a = degree then (1 : Int) else 0)).sum := by
  simp only [degreePolynomialCoefficient, degreeFamilyPolynomial, List.map_map, Function.comp_def]

theorem degree_family_polynomial_coefficient_count (listing : FiniteListing A)
    (profile : A → R → Nat) (degree : R → Nat) :
    degreePolynomialCoefficient (degreeFamilyPolynomial listing.elements profile) degree =
      (finiteCardinality ⟨subtypeListing listing (fun a => profile a = degree)⟩ : Int) := by
  rw [degree_family_polynomial_coefficient]
  exact finite_listing_indicator_count_integer listing _

theorem degree_polynomial_coefficient_outside_support (polynomial : DegreePolynomial R)
    (degree : R → Nat) (absent : degree ∉ polynomial.map Prod.fst) :
    degreePolynomialCoefficient polynomial degree = 0 := by
  unfold degreePolynomialCoefficient
  refine (congrArg List.sum (List.map_congr_left ?_)).trans (sum_map_zero_integer polynomial)
  intro term member
  exact if_neg (fun same => absent (List.mem_map.mpr ⟨term, member, same⟩))

theorem degree_polynomial_finite_support (polynomial : DegreePolynomial R) :
    ∃ support : List (R → Nat), ∀ degree, degree ∉ support →
      degreePolynomialCoefficient polynomial degree = 0 :=
  ⟨polynomial.map Prod.fst, degree_polynomial_coefficient_outside_support polynomial⟩

end ReducibleFlow.Formal

