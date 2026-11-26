module
public import EquivariantPoolHeaderRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w p
variable {V : Type u} {I : Type w} {P : Type p}

theorem equivariant_selected_reached_header_count (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (selected : InvariantPredicate headPermutation) :
    finiteCardinality ⟨equivariantExactPoolHeaderGraphListing pools tails heads owner
      tailPermutation headPermutation poolPermutation selected.val⟩ =
      finiteCardinality ⟨equivariantExactPoolHeaderGraphListing pools
        (sumListing (subtypeListing tails (fun v => selected.val (owner v))) (subtypeListing tails (fun v => ¬ selected.val (owner v))))
        (sumListing (subtypeListing heads selected.val) (subtypeListing heads (fun i => ¬ selected.val i)))
        (Sum.map (selectedHeaderOwner owner selected.val) (complementHeaderOwner owner selected.val))
        ((invariantSubsetPermutation tailPermutation (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected)).sum
          (invariantSubsetPermutation tailPermutation (complementInvariantPredicate tailPermutation
            (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected))))
        ((invariantSubsetPermutation headPermutation selected).sum
          (invariantSubsetPermutation headPermutation (complementInvariantPredicate headPermutation selected)))
        poolPermutation leftSourceRequired⟩ :=
  equivariant_exact_pool_header_count_relabel pools tails
    (sumListing (subtypeListing tails (fun v => selected.val (owner v))) (subtypeListing tails (fun v => ¬ selected.val (owner v))))
    heads (sumListing (subtypeListing heads selected.val) (subtypeListing heads (fun i => ¬ selected.val i)))
    (predicateLabelIso (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected).val)
    (predicateLabelIso selected.val) owner (Sum.map (selectedHeaderOwner owner selected.val) (complementHeaderOwner owner selected.val))
    (selected_header_owner_split_commutes owner selected.val) selected.val leftSourceRequired
    (predicate_split_left_source_required_iff selected.val)
    tailPermutation _ headPermutation _ poolPermutation
    (invariant_subset_split_commutes tailPermutation (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected))
    (invariant_subset_split_commutes headPermutation selected)

noncomputable def equivariantSelectedReachableFactor (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (selected : InvariantPredicate headPermutation) : Nat :=
  let tailSelection := ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected
  let leftTail := invariantSubsetPermutation tailPermutation tailSelection
  let rightTail := invariantSubsetPermutation tailPermutation (complementInvariantPredicate tailPermutation tailSelection)
  let leftHead := invariantSubsetPermutation headPermutation selected
  let rightHead := invariantSubsetPermutation headPermutation (complementInvariantPredicate headPermutation selected)
  finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing pools
    (subtypeListing tails (fun v => selected.val (owner v))) (subtypeListing heads selected.val)
    (selectedHeaderOwner owner selected.val) leftTail leftHead poolPermutation⟩ *
  finiteCardinality ⟨equivariantAcyclicHeaderGraphListing
    (subtypeListing tails (fun v => ¬ selected.val (owner v))) (subtypeListing heads (fun i => ¬ selected.val i))
    (complementHeaderOwner owner selected.val) rightTail rightHead⟩ *
  finiteCardinality ⟨invariantPredicateListing
    (productListing (subtypeListing tails (fun v => ¬ selected.val (owner v))) (subtypeListing heads selected.val))
    (rightTail.product leftHead)⟩

/-- The canonical reached support contributes a reached subgraph, an
unreached acyclic subgraph and precisely the independent invariant
edges from the latter's tails to the former's headers. -/
theorem equivariant_selected_reachable_factor_count (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (selected : InvariantPredicate headPermutation) :
    finiteCardinality ⟨equivariantExactPoolHeaderGraphListing pools tails heads owner
      tailPermutation headPermutation poolPermutation selected.val⟩ =
      equivariantSelectedReachableFactor pools tails heads owner tailPermutation headPermutation poolPermutation commutes selected :=
  (equivariant_selected_reached_header_count pools tails heads owner tailPermutation headPermutation poolPermutation commutes selected).trans
    (equivariant_reachable_header_layer_graph_count pools
      (subtypeListing tails (fun v => selected.val (owner v))) (subtypeListing tails (fun v => ¬ selected.val (owner v)))
      (subtypeListing heads selected.val) (subtypeListing heads (fun i => ¬ selected.val i))
      (selectedHeaderOwner owner selected.val) (complementHeaderOwner owner selected.val)
      (invariantSubsetPermutation tailPermutation (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected))
      (invariantSubsetPermutation tailPermutation (complementInvariantPredicate tailPermutation
        (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected)))
      (invariantSubsetPermutation headPermutation selected)
      (invariantSubsetPermutation headPermutation (complementInvariantPredicate headPermutation selected)) poolPermutation)

theorem equivariant_pool_reachable_factor_sum (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v)) :
    finiteCardinality ⟨equivariantPoolHeaderGraphListing pools tails heads owner tailPermutation headPermutation poolPermutation⟩ =
      ((invariantPredicateListing heads headPermutation).elements.map (fun selected =>
        equivariantSelectedReachableFactor pools tails heads owner tailPermutation headPermutation poolPermutation commutes selected)).sum :=
  (equivariant_pool_header_reachable_set_sum pools tails heads owner tailPermutation headPermutation poolPermutation commutes).trans
    (congrArg List.sum (List.map_congr_left (fun selected _ =>
      equivariant_selected_reachable_factor_count pools tails heads owner tailPermutation headPermutation poolPermutation commutes selected)))

theorem equivariant_full_reached_factor_count (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v)) :
    equivariantSelectedReachableFactor pools tails heads owner tailPermutation headPermutation poolPermutation commutes
      (allInvariantPredicate headPermutation) =
      finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing pools tails heads owner tailPermutation headPermutation poolPermutation⟩ :=
  (equivariant_selected_reachable_factor_count pools tails heads owner tailPermutation headPermutation poolPermutation commutes
    (allInvariantPredicate headPermutation)).symm.trans
    (equivariant_full_reached_header_count pools tails heads owner tailPermutation headPermutation poolPermutation)

end ReducibleFlow.Formal

