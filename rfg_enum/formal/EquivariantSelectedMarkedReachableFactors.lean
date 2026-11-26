module
public import EquivariantMarkedPoolRelabeling
public import EquivariantReachableMarkedSinkLayers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w p
variable {V : Type u} {I : Type w} {P : Type p}

theorem predicate_split_restricted_marks_iff (selected marked : I → Prop) (head : I) :
    Sum.elim (fun i : {i // selected i} => marked i.val) (fun i : {i // ¬ selected i} => marked i.val)
      ((predicateLabelIso selected).forward head) ↔ marked head := by
  classical
  change Sum.elim _ _ (predicateSplit selected head) ↔ marked head
  unfold predicateSplit
  by_cases present : selected head
  · rw [dif_pos present]
    exact Iff.rfl
  · rw [dif_neg present]
    exact Iff.rfl

theorem equivariant_selected_marked_reached_header_count
    (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (marked : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (selected : InvariantPredicate headPermutation) :
    finiteCardinality ⟨equivariantExactMarkedPoolHeaderGraphListing pools tails heads owner marked
      tailPermutation headPermutation poolPermutation selected.val⟩ =
      finiteCardinality ⟨equivariantExactMarkedPoolHeaderGraphListing pools
        (sumListing (subtypeListing tails (fun v => selected.val (owner v))) (subtypeListing tails (fun v => ¬ selected.val (owner v))))
        (sumListing (subtypeListing heads selected.val) (subtypeListing heads (fun i => ¬ selected.val i)))
        (Sum.map (selectedHeaderOwner owner selected.val) (complementHeaderOwner owner selected.val))
        (Sum.elim (fun i => marked i.val) (fun i => marked i.val))
        ((invariantSubsetPermutation tailPermutation (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected)).sum
          (invariantSubsetPermutation tailPermutation (complementInvariantPredicate tailPermutation
            (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected))))
        ((invariantSubsetPermutation headPermutation selected).sum
          (invariantSubsetPermutation headPermutation (complementInvariantPredicate headPermutation selected)))
        poolPermutation leftSourceRequired⟩ :=
  equivariant_exact_marked_pool_header_count_relabel pools tails
    (sumListing (subtypeListing tails (fun v => selected.val (owner v))) (subtypeListing tails (fun v => ¬ selected.val (owner v))))
    heads (sumListing (subtypeListing heads selected.val) (subtypeListing heads (fun i => ¬ selected.val i)))
    (predicateLabelIso (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected).val)
    (predicateLabelIso selected.val) owner (Sum.map (selectedHeaderOwner owner selected.val) (complementHeaderOwner owner selected.val))
    (selected_header_owner_split_commutes owner selected.val) marked (Sum.elim (fun i => marked i.val) (fun i => marked i.val))
    (predicate_split_restricted_marks_iff selected.val marked) selected.val leftSourceRequired
    (predicate_split_left_source_required_iff selected.val)
    tailPermutation _ headPermutation _ poolPermutation
    (invariant_subset_split_commutes tailPermutation (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected))
    (invariant_subset_split_commutes headPermutation selected)

noncomputable def equivariantSelectedMarkedReachableFactor
    (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (marked : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (selected : InvariantPredicate headPermutation) : Nat :=
  let tailSelection := ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected
  let leftTail := invariantSubsetPermutation tailPermutation tailSelection
  let rightTail := invariantSubsetPermutation tailPermutation (complementInvariantPredicate tailPermutation tailSelection)
  let leftHead := invariantSubsetPermutation headPermutation selected
  let rightHead := invariantSubsetPermutation headPermutation (complementInvariantPredicate headPermutation selected)
  finiteCardinality ⟨equivariantReachableMarkedPoolHeaderGraphListing pools
    (subtypeListing tails (fun v => selected.val (owner v))) (subtypeListing heads selected.val)
    (selectedHeaderOwner owner selected.val) (fun i => marked i.val) leftTail leftHead poolPermutation⟩ *
  finiteCardinality ⟨equivariantMarkedSinkHeaderGraphListing
    (subtypeListing tails (fun v => ¬ selected.val (owner v))) (subtypeListing heads (fun i => ¬ selected.val i))
    (complementHeaderOwner owner selected.val) (fun i => marked i.val) rightTail rightHead⟩ *
  finiteCardinality ⟨equivariantRestrictedSinkCrossListing
    (subtypeListing tails (fun v => ¬ selected.val (owner v))) (subtypeListing heads selected.val)
    (complementHeaderOwner owner selected.val) (fun i => marked i.val) rightTail leftHead⟩

/-- The marked restriction survives both pieces of the canonical reached
support decomposition, including its restriction on the outgoing cross edges. -/
theorem equivariant_selected_marked_reachable_factor_count
    (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (marked : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (selected : InvariantPredicate headPermutation) :
    finiteCardinality ⟨equivariantExactMarkedPoolHeaderGraphListing pools tails heads owner marked
      tailPermutation headPermutation poolPermutation selected.val⟩ =
      equivariantSelectedMarkedReachableFactor pools tails heads owner marked
        tailPermutation headPermutation poolPermutation commutes selected :=
  (equivariant_selected_marked_reached_header_count pools tails heads owner marked
    tailPermutation headPermutation poolPermutation commutes selected).trans
    (equivariant_reachable_marked_sink_layer_count pools
      (subtypeListing tails (fun v => selected.val (owner v))) (subtypeListing tails (fun v => ¬ selected.val (owner v)))
      (subtypeListing heads selected.val) (subtypeListing heads (fun i => ¬ selected.val i))
      (selectedHeaderOwner owner selected.val) (complementHeaderOwner owner selected.val)
      (fun i => marked i.val) (fun i => marked i.val)
      (invariantSubsetPermutation tailPermutation (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected))
      (invariantSubsetPermutation tailPermutation (complementInvariantPredicate tailPermutation
        (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected)))
      (invariantSubsetPermutation headPermutation selected)
      (invariantSubsetPermutation headPermutation (complementInvariantPredicate headPermutation selected)) poolPermutation)

theorem equivariant_marked_pool_reachable_factor_sum
    (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (marked : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v)) :
    finiteCardinality ⟨equivariantMarkedPoolHeaderGraphListing pools tails heads owner marked
      tailPermutation headPermutation poolPermutation⟩ =
      ((invariantPredicateListing heads headPermutation).elements.map (fun selected =>
        equivariantSelectedMarkedReachableFactor pools tails heads owner marked
          tailPermutation headPermutation poolPermutation commutes selected)).sum :=
  (equivariant_marked_pool_exact_reached_sum pools tails heads owner marked
    tailPermutation headPermutation poolPermutation commutes).trans
    (congrArg List.sum (List.map_congr_left (fun selected _ =>
      equivariant_selected_marked_reachable_factor_count pools tails heads owner marked
        tailPermutation headPermutation poolPermutation commutes selected)))

theorem equivariant_proper_marked_pool_factor_sum
    (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (marked : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v)) :
    finiteCardinality ⟨equivariantProperMarkedPoolHeaderGraphListing pools tails heads owner marked
      tailPermutation headPermutation poolPermutation⟩ =
      ((subtypeListing (invariantPredicateListing heads headPermutation)
        (fun selected => selected ≠ allInvariantPredicate headPermutation)).elements.map (fun selected =>
        equivariantSelectedMarkedReachableFactor pools tails heads owner marked
          tailPermutation headPermutation poolPermutation commutes selected.val)).sum :=
  (cardinality_sigma
    (subtypeListing (invariantPredicateListing heads headPermutation)
      (fun selected => selected ≠ allInvariantPredicate headPermutation))
    (fun selected => ⟨equivariantExactMarkedPoolHeaderGraphListing pools tails heads owner marked
      tailPermutation headPermutation poolPermutation selected.val.val⟩)
    ⟨equivariantProperMarkedPoolHeaderGraphListing pools tails heads owner marked
      tailPermutation headPermutation poolPermutation⟩).trans
    (congrArg List.sum (List.map_congr_left (fun selected _ =>
      equivariant_selected_marked_reachable_factor_count pools tails heads owner marked
        tailPermutation headPermutation poolPermutation commutes selected.val)))

theorem equivariant_marked_pool_reachable_factor_recurrence
    (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (marked : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v)) :
    finiteCardinality ⟨equivariantMarkedPoolHeaderGraphListing pools tails heads owner marked
      tailPermutation headPermutation poolPermutation⟩ =
      finiteCardinality ⟨equivariantReachableMarkedPoolHeaderGraphListing pools tails heads owner marked
        tailPermutation headPermutation poolPermutation⟩ +
      ((subtypeListing (invariantPredicateListing heads headPermutation)
        (fun selected => selected ≠ allInvariantPredicate headPermutation)).elements.map (fun selected =>
        equivariantSelectedMarkedReachableFactor pools tails heads owner marked
          tailPermutation headPermutation poolPermutation commutes selected.val)).sum :=
  (equivariant_marked_pool_full_proper_count pools tails heads owner marked
    tailPermutation headPermutation poolPermutation commutes).trans
    (congrArg (fun count => finiteCardinality ⟨equivariantReachableMarkedPoolHeaderGraphListing pools tails heads owner marked
      tailPermutation headPermutation poolPermutation⟩ + count)
      (equivariant_proper_marked_pool_factor_sum pools tails heads owner marked
        tailPermutation headPermutation poolPermutation commutes))

end ReducibleFlow.Formal

