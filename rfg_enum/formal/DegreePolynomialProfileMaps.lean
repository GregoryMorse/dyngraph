module
public import BipartitePolynomialProducts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {R : Type u} {S : Type w} {A : Type q}

open Classical

def degreePolynomialMapProfile (transform : (R → Nat) → S → Nat)
    (polynomial : DegreePolynomial R) : DegreePolynomial S :=
  polynomial.map (fun term => (transform term.fst, term.snd))

theorem degree_polynomial_map_profile_family (transform : (R → Nat) → S → Nat)
    (labels : List A) (profile : A → R → Nat) :
    degreePolynomialMapProfile transform (degreeFamilyPolynomial labels profile) =
      degreeFamilyPolynomial labels (fun a => transform (profile a)) := by
  simp only [degreePolynomialMapProfile, degreeFamilyPolynomial, List.map_map, Function.comp_def]

theorem degree_polynomial_map_profile_coefficient (transform : (R → Nat) → S → Nat)
    (polynomial : DegreePolynomial R) (degree : S → Nat) :
    degreePolynomialCoefficient (degreePolynomialMapProfile transform polynomial) degree =
      (polynomial.map (fun term => if transform term.fst = degree then term.snd else 0)).sum := by
  simp only [degreePolynomialCoefficient, degreePolynomialMapProfile, List.map_map, Function.comp_def]

theorem degree_polynomial_map_profile_coefficient_congr (transform : (R → Nat) → S → Nat)
    (injective : ∀ first second, transform first = transform second → first = second)
    (first second : DegreePolynomial R)
    (same : ∀ degree, degreePolynomialCoefficient first degree = degreePolynomialCoefficient second degree)
    (degree : S → Nat) :
    degreePolynomialCoefficient (degreePolynomialMapProfile transform first) degree =
      degreePolynomialCoefficient (degreePolynomialMapProfile transform second) degree := by
  rw [degree_polynomial_map_profile_coefficient, degree_polynomial_map_profile_coefficient]
  by_cases represented : ∃ profile, transform profile = degree
  · obtain ⟨profile, image⟩ := represented
    have flags : (fun term : (R → Nat) × Int => if transform term.fst = degree then term.snd else 0) =
        (fun term => if term.fst = profile then term.snd else 0) := by
      funext term
      have equal : transform term.fst = degree ↔ term.fst = profile :=
        ⟨fun hit => injective _ _ (hit.trans image.symm), fun hit => hit ▸ image⟩
      simp only [equal]
    rw [flags]
    exact same profile
  · have flags : (fun term : (R → Nat) × Int => if transform term.fst = degree then term.snd else 0) =
        (fun _ => 0) := by
      funext term
      exact if_neg (fun image => represented ⟨term.fst, image⟩)
    rw [flags, sum_map_zero_integer, sum_map_zero_integer]

theorem degree_polynomial_map_profile_multiply (transform : (R → Nat) → S → Nat)
    (additive : ∀ first second, transform (fun r => first r + second r) =
      fun s => transform first s + transform second s) (first second : DegreePolynomial R) :
    degreePolynomialMapProfile transform (degreePolynomialMultiply first second) =
      degreePolynomialMultiply (degreePolynomialMapProfile transform first)
        (degreePolynomialMapProfile transform second) := by
  unfold degreePolynomialMapProfile degreePolynomialMultiply
  rw [List.map_flatMap, List.flatMap_map]
  apply congrArg (fun row => second.flatMap row)
  funext right
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro left _
  apply Prod.ext
  · exact additive left.fst right.fst
  · rfl

theorem degree_polynomial_map_profile_one (transform : (R → Nat) → S → Nat)
    (zero : transform (fun _ => 0) = fun _ => 0) :
    degreePolynomialMapProfile transform (degreePolynomialOne R) = degreePolynomialOne S := by
  simp only [degreePolynomialMapProfile, degreePolynomialOne, List.map_cons, List.map_nil, zero]

theorem degree_polynomial_map_profile_power (transform : (R → Nat) → S → Nat)
    (zero : transform (fun _ => 0) = fun _ => 0)
    (additive : ∀ first second, transform (fun r => first r + second r) =
      fun s => transform first s + transform second s) (polynomial : DegreePolynomial R) (n : Nat) :
    degreePolynomialMapProfile transform (degreePolynomialPower polynomial n) =
      degreePolynomialPower (degreePolynomialMapProfile transform polynomial) n := by
  induction n with
  | zero => exact degree_polynomial_map_profile_one transform zero
  | succ n ih =>
    rw [degreePolynomialPower, degree_polynomial_map_profile_multiply transform additive, ih]
    rfl

end ReducibleFlow.Formal

