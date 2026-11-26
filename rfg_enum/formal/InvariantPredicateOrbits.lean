module
public import OrbitCycleProfiles

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev InvariantPredicate (permutation : LabelIso V V) :=
  {P : V → Prop // ∀ v, P v ↔ P (permutation.forward v)}

theorem invariant_predicate_constant_on_orbit {permutation : LabelIso V V}
    (predicate : InvariantPredicate permutation) {a b : V}
    (same : SamePermutationOrbit permutation a b) : predicate.val a ↔ predicate.val b := by
  induction same with
  | refl => exact Iff.rfl
  | @tail c d before step ih =>
    rcases step with next | previous
    · exact ih.trans (next ▸ predicate.property c)
    · exact ih.trans (previous ▸ (predicate.property d).symm)

def invariantPredicateOrbitLabels (permutation : LabelIso V V) :
    LabelIso (InvariantPredicate permutation) (PermutationOrbit permutation → Prop) where
  forward := fun predicate => Quotient.lift predicate.val
    (fun _ _ same => propext (invariant_predicate_constant_on_orbit predicate same))
  backward := fun predicate => ⟨fun v => predicate (permutationOrbitOf permutation v),
    fun v => Iff.of_eq (congrArg predicate (permutation_orbit_forward permutation v).symm)⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := by
    intro predicate
    funext orbit
    induction orbit using Quotient.inductionOn with
    | h v => rfl

noncomputable def invariantPredicateListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (InvariantPredicate permutation) :=
  subtypeListing (predicateListing vertices.elements vertices.complete) _

theorem invariant_predicate_orbit_count (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨invariantPredicateListing vertices permutation⟩ =
      2 ^ (quotientListing vertices (permutationOrbitSetoid permutation)).elements.length := by
  let orbits := quotientListing vertices (permutationOrbitSetoid permutation)
  let labels := invariantPredicateOrbitLabels permutation
  exact (cardinality_bijection _ ⟨predicateListing orbits.elements orbits.complete⟩ labels.forward labels.backward
    labels.left_inverse labels.right_inverse).trans (cardinality_predicates orbits _)

end ReducibleFlow.Formal

