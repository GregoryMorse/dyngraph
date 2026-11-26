module
public import EquivariantSelectedSourceLayers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {I : Type v}

/-- The remaining equivariant acyclic core and the independent allowed
cross edges after a union of source-header orbits has been selected. -/
noncomputable def equivariantSelectedSourceFactor (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (selected : InvariantPredicate headPermutation) : Nat :=
  let tailSelection := ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected
  let remainingTails := subtypeListing tails (fun v => ¬ selected.val (owner v))
  let remainingHeads := subtypeListing heads (fun i => ¬ selected.val i)
  let remainingTailPermutation := invariantSubsetPermutation tailPermutation
    (complementInvariantPredicate tailPermutation tailSelection)
  let remainingHeadPermutation := invariantSubsetPermutation headPermutation
    (complementInvariantPredicate headPermutation selected)
  finiteCardinality ⟨equivariantAcyclicHeaderGraphListing remainingTails remainingHeads
    (complementHeaderOwner owner selected.val) remainingTailPermutation remainingHeadPermutation⟩ *
    finiteCardinality ⟨invariantPredicateListing
      (productListing (subtypeListing tails (fun v => selected.val (owner v))) remainingHeads)
      ((invariantSubsetPermutation tailPermutation tailSelection).product remainingHeadPermutation)⟩

theorem equivariant_selected_source_factor_count (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (selected : InvariantPredicate headPermutation) :
    finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing tails heads owner selected.val
      tailPermutation headPermutation⟩ =
        equivariantSelectedSourceFactor tails heads owner tailPermutation headPermutation commutes selected :=
  (equivariant_selected_source_header_count tails heads owner tailPermutation headPermutation commutes selected).trans
    (equivariant_source_header_layer_count
      (subtypeListing tails (fun v => selected.val (owner v)))
      (subtypeListing tails (fun v => ¬ selected.val (owner v)))
      (subtypeListing heads selected.val) (subtypeListing heads (fun i => ¬ selected.val i))
      (selectedHeaderOwner owner selected.val) (complementHeaderOwner owner selected.val)
      (invariantSubsetPermutation tailPermutation
        (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected))
      (invariantSubsetPermutation tailPermutation (complementInvariantPredicate tailPermutation
        (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected)))
      (invariantSubsetPermutation headPermutation selected)
      (invariantSubsetPermutation headPermutation (complementInvariantPredicate headPermutation selected)))

theorem equivariant_source_orbit_factor_count (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (selected : PermutationOrbit headPermutation → Prop) :
    finiteCardinality ⟨selectedEventListing
      (equivariantAcyclicHeaderGraphListing tails heads owner tailPermutation headPermutation)
      (quotientListing heads (permutationOrbitSetoid headPermutation))
      (fun graph orbit => Source
        (PermutationOrbitRelation (headerCondensation owner graph.val.val) headPermutation) orbit) selected⟩ =
      equivariantSelectedSourceFactor tails heads owner tailPermutation headPermutation commutes
        (sourceOrbitSelectionPredicate headPermutation selected) :=
  (equivariant_source_orbit_event_count tails heads owner tailPermutation headPermutation commutes selected).trans
    (equivariant_selected_source_factor_count tails heads owner tailPermutation headPermutation commutes
      (sourceOrbitSelectionPredicate headPermutation selected))

theorem equivariant_header_source_recurrence (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (nonempty : Nonempty I) :
    (finiteCardinality ⟨equivariantAcyclicHeaderGraphListing tails heads owner tailPermutation headPermutation⟩ : Int) =
      ((predicateCandidates (quotientListing heads (permutationOrbitSetoid headPermutation)).elements).map
        (fun selected =>
          (if selectionSize (quotientListing heads (permutationOrbitSetoid headPermutation)).elements selected = 0
            then 0 else AlternatingSign
              (selectionSize (quotientListing heads (permutationOrbitSetoid headPermutation)).elements selected + 1)) *
          (equivariantSelectedSourceFactor tails heads owner tailPermutation headPermutation commutes
            (sourceOrbitSelectionPredicate headPermutation selected) : Int))).sum := by
  have sieve := equivariant_header_condensation_source_sieve tails heads owner tailPermutation headPermutation commutes nonempty
  refine sieve.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [equivariant_source_orbit_factor_count tails heads owner tailPermutation headPermutation commutes selected]

end ReducibleFlow.Formal

