module
public import ColumnPolynomialFactors

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {R : Type u} {A : Type w} {B : A → Type q}

open Classical

def degreeMonomialProduct (first second : (R → Nat) × Int) : (R → Nat) × Int :=
  (fun r => first.fst r + second.fst r, first.snd * second.snd)

/-- Distributive multiplication of signed monomial expansions. The
right factor is the outer list, matching the order of Pi candidates. -/
def degreePolynomialMultiply (first second : DegreePolynomial R) : DegreePolynomial R :=
  second.flatMap (fun term => first.map (fun other => degreeMonomialProduct other term))

def degreePolynomialOne (R : Type u) : DegreePolynomial R := [(fun _ => 0, 1)]

def degreePolynomialProduct : List (DegreePolynomial R) → DegreePolynomial R
  | [] => degreePolynomialOne R
  | polynomial :: polynomials => degreePolynomialMultiply polynomial (degreePolynomialProduct polynomials)

def degreePolynomialPower (polynomial : DegreePolynomial R) : Nat → DegreePolynomial R
  | 0 => degreePolynomialOne R
  | n + 1 => degreePolynomialMultiply polynomial (degreePolynomialPower polynomial n)

def degreeSignedFamilyPolynomial (labels : List A) (profile : A → R → Nat)
    (weight : A → Int) : DegreePolynomial R := labels.map (fun a => (profile a, weight a))

theorem degree_polynomial_coefficient_multiply (first second : DegreePolynomial R) (degree : R → Nat) :
    degreePolynomialCoefficient (degreePolynomialMultiply first second) degree =
      (second.map (fun right => (first.map (fun left =>
        if (fun r => left.fst r + right.fst r) = degree then left.snd * right.snd else 0)).sum)).sum := by
  unfold degreePolynomialCoefficient degreePolynomialMultiply
  rw [flat_map_weight_sum_integer]
  simp only [List.map_map, Function.comp_def, degreeMonomialProduct]

theorem degree_polynomial_multiply_zero_right (polynomial : DegreePolynomial R) :
    degreePolynomialMultiply polynomial [] = [] := rfl

theorem degree_polynomial_multiply_zero_left (polynomial : DegreePolynomial R) :
    degreePolynomialMultiply [] polynomial = [] := by
  induction polynomial with
  | nil => rfl
  | cons term polynomial ih =>
    simp only [degreePolynomialMultiply, List.flatMap_cons, List.map_nil, List.nil_append] at *
    exact ih

theorem degree_polynomial_product_zero_member (polynomials : List (DegreePolynomial R))
    (zero : [] ∈ polynomials) : degreePolynomialProduct polynomials = [] := by
  induction polynomials with
  | nil => cases zero
  | cons polynomial polynomials ih =>
    rcases List.mem_cons.mp zero with same | member
    · subst polynomial
      exact degree_polynomial_multiply_zero_left _
    · rw [degreePolynomialProduct, ih member, degree_polynomial_multiply_zero_right]

theorem degree_polynomial_product_constant (polynomial : DegreePolynomial R) (labels : List A) :
    degreePolynomialProduct (labels.map (fun _ => polynomial)) = degreePolynomialPower polynomial labels.length := by
  induction labels with
  | nil => rfl
  | cons a labels ih =>
    simp only [List.map_cons, List.length_cons, degreePolynomialProduct, degreePolynomialPower, ih]

theorem pi_set_degree_sum [DecidableEq A] (profile : ∀ a, B a → R → Nat)
    (g : ∀ a, B a) (a : A) (b : B a) {labels : List A} (fresh : a ∉ labels) :
    (fun r => ((a :: labels).map (fun x => profile x (piSet g a b x) r)).sum) =
      (fun r => profile a b r + (labels.map (fun x => profile x (g x) r)).sum) := by
  funext r
  rw [List.map_cons, List.sum_cons, pi_set_at]
  apply congrArg (fun value => profile a b r + value)
  apply congrArg List.sum
  apply List.map_congr_left
  intro x member
  have different : x ≠ a := fun same => fresh (same ▸ member)
  rw [pi_set_other g a b x different]

theorem degree_polynomial_product_pi_candidates [DecidableEq A]
    (values : ∀ a, List (B a)) (defaultValue : ∀ a, B a)
    (profile : ∀ a, B a → R → Nat) (weight : ∀ a, B a → Int)
    {labels : List A} (nodup : labels.Nodup) :
    degreePolynomialProduct (labels.map (fun a => degreeSignedFamilyPolynomial (values a) (profile a) (weight a))) =
      degreeSignedFamilyPolynomial (piCandidates values defaultValue labels)
        (fun g r => (labels.map (fun a => profile a (g a) r)).sum)
        (fun g => (labels.map (fun a => weight a (g a))).prod) := by
  induction labels with
  | nil => rfl
  | cons a labels ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    rw [List.map_cons, degreePolynomialProduct, ih tail]
    unfold degreePolynomialMultiply degreeSignedFamilyPolynomial
    rw [List.flatMap_map, piCandidates, List.map_flatMap]
    apply congrArg (fun row => (piCandidates values defaultValue labels).flatMap row)
    funext g
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro b _
    apply Prod.ext
    · exact (pi_set_degree_sum profile g a b fresh).symm
    · exact (pi_set_weight_product_integer weight g a b fresh).symm

theorem degree_polynomial_product_general_pi (domain : FiniteListing A)
    (fibers : ∀ a, FiniteListing (B a)) (profile : ∀ a, B a → R → Nat) (weight : ∀ a, B a → Int) :
    degreePolynomialProduct (domain.elements.map (fun a =>
      degreeSignedFamilyPolynomial (fibers a).elements (profile a) (weight a))) =
      degreeSignedFamilyPolynomial (generalPiListing domain fibers).elements
        (fun g r => (domain.elements.map (fun a => profile a (g a) r)).sum)
        (fun g => (domain.elements.map (fun a => weight a (g a))).prod) := by
  by_cases populated : ∀ a, Nonempty (B a)
  · simp only [generalPiListing, dif_pos populated]
    exact degree_polynomial_product_pi_candidates _ _ _ _ domain.nodup
  · simp only [generalPiListing, dif_neg populated, degreeSignedFamilyPolynomial, List.map_nil]
    have missing : ∃ a, ¬ Nonempty (B a) := Classical.byContradiction (fun absent =>
      populated (fun a => Classical.byContradiction (fun empty => absent ⟨a, empty⟩)))
    obtain ⟨a, empty⟩ := missing
    have emptyFiber : (fibers a).elements = [] := by
      cases shape : (fibers a).elements with
      | nil => rfl
      | cons b rest => exact False.elim (empty ⟨b⟩)
    apply degree_polynomial_product_zero_member
    exact List.mem_map.mpr ⟨a, domain.complete a, by rw [emptyFiber]; rfl⟩

end ReducibleFlow.Formal

