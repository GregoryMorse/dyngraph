module
public import EquivariantMarkedPoolReachability
public import EquivariantReachableHeaderRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v p
variable {V : Type u} {I : Type v} {P : Type p}

abbrev EquivariantProperMarkedPoolHeaderGraph (owner : V → I) (marked : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :=
  Sigma (fun required : {required : InvariantPredicate headPermutation // required ≠ allInvariantPredicate headPermutation} =>
    EquivariantExactMarkedPoolHeaderGraph owner marked tailPermutation headPermutation poolPermutation required.val.val)

noncomputable def equivariantProperMarkedPoolHeaderGraphListing
    (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (marked : I → Prop) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :
    FiniteListing (EquivariantProperMarkedPoolHeaderGraph owner marked tailPermutation headPermutation poolPermutation) :=
  sigmaListing (subtypeListing (invariantPredicateListing heads headPermutation)
    (fun required => required ≠ allInvariantPredicate headPermutation))
    (fun required => equivariantExactMarkedPoolHeaderGraphListing pools tails heads owner marked
      tailPermutation headPermutation poolPermutation required.val.val)

def equivariantMarkedPoolFullReachLabels (owner : V → I) (marked : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :
    LabelIso
      (EquivariantExactMarkedPoolHeaderGraph owner marked tailPermutation headPermutation poolPermutation
        (allInvariantPredicate headPermutation).val)
      (EquivariantReachableMarkedPoolHeaderGraph owner marked tailPermutation headPermutation poolPermutation) where
  forward graph := ⟨graph.val, fun head => (graph.property head).mpr True.intro⟩
  backward graph := ⟨graph.val, fun head => ⟨fun _ => True.intro, fun _ => graph.property head⟩⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

theorem equivariant_marked_pool_full_reached_count
    (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (marked : I → Prop) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :
    finiteCardinality ⟨equivariantExactMarkedPoolHeaderGraphListing pools tails heads owner marked
      tailPermutation headPermutation poolPermutation (allInvariantPredicate headPermutation).val⟩ =
      finiteCardinality ⟨equivariantReachableMarkedPoolHeaderGraphListing pools tails heads owner marked
        tailPermutation headPermutation poolPermutation⟩ := by
  let labels := equivariantMarkedPoolFullReachLabels owner marked tailPermutation headPermutation poolPermutation
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

/-- The full reached support is isolated from the actual unique-support
decomposition. Empty and full supports are included without extra premises. -/
theorem equivariant_marked_pool_full_proper_count
    (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (marked : I → Prop) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v)) :
    finiteCardinality ⟨equivariantMarkedPoolHeaderGraphListing pools tails heads owner marked
      tailPermutation headPermutation poolPermutation⟩ =
      finiteCardinality ⟨equivariantReachableMarkedPoolHeaderGraphListing pools tails heads owner marked
        tailPermutation headPermutation poolPermutation⟩ +
      finiteCardinality ⟨equivariantProperMarkedPoolHeaderGraphListing pools tails heads owner marked
        tailPermutation headPermutation poolPermutation⟩ := by
  have decomposed := equivariant_marked_pool_exact_reached_sum pools tails heads owner marked
    tailPermutation headPermutation poolPermutation commutes
  rw [finite_listing_sum_remove_point (invariantPredicateListing heads headPermutation)
    (allInvariantPredicate headPermutation),
    equivariant_marked_pool_full_reached_count pools tails heads owner marked tailPermutation headPermutation poolPermutation] at decomposed
  let requirements := subtypeListing (invariantPredicateListing heads headPermutation)
    (fun required => required ≠ allInvariantPredicate headPermutation)
  have proper := cardinality_sigma requirements
    (fun required => ⟨equivariantExactMarkedPoolHeaderGraphListing pools tails heads owner marked
      tailPermutation headPermutation poolPermutation required.val.val⟩)
    ⟨equivariantProperMarkedPoolHeaderGraphListing pools tails heads owner marked
      tailPermutation headPermutation poolPermutation⟩
  exact decomposed.trans (congrArg (fun count =>
    finiteCardinality ⟨equivariantReachableMarkedPoolHeaderGraphListing pools tails heads owner marked
      tailPermutation headPermutation poolPermutation⟩ + count) proper.symm)

end ReducibleFlow.Formal


