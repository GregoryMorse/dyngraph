module
public import EquivariantOrbitMaps

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

def sumLeftPredicate : Sum A B → Prop
  | .inl _ => True
  | .inr _ => False

theorem sum_permutation_orbit_no_cross (first : LabelIso A A) (second : LabelIso B B) (a : A) (b : B) :
    ¬ SamePermutationOrbit (first.sum second) (Sum.inl a) (Sum.inr b) := by
  let selected : InvariantPredicate (first.sum second) := ⟨sumLeftPredicate, by
    intro v
    cases v <;> exact Iff.rfl⟩
  intro same
  exact (invariant_predicate_constant_on_orbit selected same).mp True.intro

def sumPermutationOrbitDecode (first : LabelIso A A) (second : LabelIso B B) :
    PermutationOrbit (first.sum second) → Sum (PermutationOrbit first) (PermutationOrbit second) :=
  Quotient.lift (fun v => match v with
    | .inl a => .inl (permutationOrbitOf first a)
    | .inr b => .inr (permutationOrbitOf second b)) (by
      intro a b same
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl (permutation_orbit_eq_iff.mpr
            ((same_permutation_orbit_embedding_iff first (first.sum second) Sum.inl Sum.inl.inj
              (fun _ => rfl) a b).mp same))
        | inr b => exact False.elim (sum_permutation_orbit_no_cross first second a b same)
      | inr a =>
        cases b with
        | inl b => exact False.elim (sum_permutation_orbit_no_cross first second b a
            (same_permutation_orbit_symm same))
        | inr b => exact congrArg Sum.inr (permutation_orbit_eq_iff.mpr
            ((same_permutation_orbit_embedding_iff second (first.sum second) Sum.inr Sum.inr.inj
              (fun _ => rfl) a b).mp same)))

def sumPermutationOrbitLabels (first : LabelIso A A) (second : LabelIso B B) :
    LabelIso (Sum (PermutationOrbit first) (PermutationOrbit second)) (PermutationOrbit (first.sum second)) where
  forward v := match v with
    | .inl orbit => equivariantOrbitMap first (first.sum second) Sum.inl (fun _ => rfl) orbit
    | .inr orbit => equivariantOrbitMap second (first.sum second) Sum.inr (fun _ => rfl) orbit
  backward := sumPermutationOrbitDecode first second
  left_inverse := by
    intro v
    cases v with
    | inl orbit => induction orbit using Quotient.inductionOn with | h a => rfl
    | inr orbit => induction orbit using Quotient.inductionOn with | h b => rfl
  right_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h v => cases v <;> rfl

theorem sum_permutation_left_orbit_length (firstVertices : FiniteListing A) (secondVertices : FiniteListing B)
    (first : LabelIso A A) (second : LabelIso B B) (orbit : PermutationOrbit first) :
    PermutationOrbitLength firstVertices first orbit =
      PermutationOrbitLength (sumListing firstVertices secondVertices) (first.sum second)
        ((sumPermutationOrbitLabels first second).forward (Sum.inl orbit)) :=
  equivariant_orbit_length_preserved firstVertices (sumListing firstVertices secondVertices)
    first (first.sum second) Sum.inl Sum.inl.inj (fun _ => rfl) orbit

theorem sum_permutation_right_orbit_length (firstVertices : FiniteListing A) (secondVertices : FiniteListing B)
    (first : LabelIso A A) (second : LabelIso B B) (orbit : PermutationOrbit second) :
    PermutationOrbitLength secondVertices second orbit =
      PermutationOrbitLength (sumListing firstVertices secondVertices) (first.sum second)
        ((sumPermutationOrbitLabels first second).forward (Sum.inr orbit)) :=
  equivariant_orbit_length_preserved secondVertices (sumListing firstVertices secondVertices)
    second (first.sum second) Sum.inr Sum.inr.inj (fun _ => rfl) orbit

end ReducibleFlow.Formal

