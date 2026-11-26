module
public import EquivariantSinkCoReachLayers
public import EquivariantSinkCoReachRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v p
variable {V : Type u} {I : Type v} {P : Type p}

theorem equivariant_selected_coreached_header_count (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P)
    (commutes : ∀ v, owner (tail.forward v) = head.forward (owner v))
    (selected : InvariantPredicate head) :
    finiteCardinality ⟨equivariantExactCoReachSinkPoolHeaderGraphListing pools tails heads owner tail head pool selected⟩ =
      finiteCardinality ⟨equivariantExactCoReachSinkPoolHeaderGraphListing pools
        (sumListing (subtypeListing tails (fun v => selected.val (owner v))) (subtypeListing tails (fun v => ¬ selected.val (owner v))))
        (sumListing (subtypeListing heads selected.val) (subtypeListing heads (fun i => ¬ selected.val i)))
        (Sum.map (selectedHeaderOwner owner selected.val) (complementHeaderOwner owner selected.val))
        ((invariantSubsetPermutation tail (ownerPullbackInvariantPredicate owner tail head commutes selected)).sum
          (invariantSubsetPermutation tail (complementInvariantPredicate tail (ownerPullbackInvariantPredicate owner tail head commutes selected))))
        ((invariantSubsetPermutation head selected).sum (invariantSubsetPermutation head (complementInvariantPredicate head selected)))
        pool (coReachLayerLeftSupport (invariantSubsetPermutation head selected)
          (invariantSubsetPermutation head (complementInvariantPredicate head selected)))⟩ :=
  equivariant_exact_coreach_sink_pool_count_relabel pools tails
    (sumListing (subtypeListing tails (fun v => selected.val (owner v)))
      (subtypeListing tails (fun v => ¬ selected.val (owner v)))) heads
    (sumListing (subtypeListing heads selected.val) (subtypeListing heads (fun i => ¬ selected.val i)))
    (predicateLabelIso (ownerPullbackInvariantPredicate owner tail head commutes selected).val)
    (predicateLabelIso selected.val) owner (Sum.map (selectedHeaderOwner owner selected.val) (complementHeaderOwner owner selected.val))
    (selected_header_owner_split_commutes owner selected.val) tail _ head _ pool
    (invariant_subset_split_commutes tail (ownerPullbackInvariantPredicate owner tail head commutes selected))
    (invariant_subset_split_commutes head selected) selected _
    (predicate_split_left_source_required_iff selected.val)

noncomputable def equivariantSelectedCoReachSinkFactor (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P)
    (commutes : ∀ v, owner (tail.forward v) = head.forward (owner v))
    (selected : InvariantPredicate head) : Nat :=
  let tailSelection := ownerPullbackInvariantPredicate owner tail head commutes selected
  let leftTail := invariantSubsetPermutation tail tailSelection
  let rightTail := invariantSubsetPermutation tail (complementInvariantPredicate tail tailSelection)
  let leftHead := invariantSubsetPermutation head selected
  let rightHead := invariantSubsetPermutation head (complementInvariantPredicate head selected)
  finiteCardinality ⟨equivariantCoReachSinkPoolHeaderGraphListing pools
    (subtypeListing tails (fun v => selected.val (owner v))) (subtypeListing heads selected.val)
    (selectedHeaderOwner owner selected.val) leftTail leftHead pool⟩ *
  finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing
    (sumListing pools (subtypeListing tails (fun v => selected.val (owner v))))
    (subtypeListing tails (fun v => ¬ selected.val (owner v))) (subtypeListing heads (fun i => ¬ selected.val i))
    (complementHeaderOwner owner selected.val) rightTail rightHead (pool.sum leftTail)⟩

/-- The exact co-reaching support contributes a co-reaching graph and a
reachable remainder fed by the original pools and all selected tails. -/
theorem equivariant_selected_coreach_sink_factor_count (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P)
    (commutes : ∀ v, owner (tail.forward v) = head.forward (owner v))
    (selected : InvariantPredicate head) :
    finiteCardinality ⟨equivariantExactCoReachSinkPoolHeaderGraphListing pools tails heads owner tail head pool selected⟩ =
      equivariantSelectedCoReachSinkFactor pools tails heads owner tail head pool commutes selected :=
  (equivariant_selected_coreached_header_count pools tails heads owner tail head pool commutes selected).trans
    (equivariant_sink_co_reach_layer_graph_count pools
      (subtypeListing tails (fun v => selected.val (owner v))) (subtypeListing tails (fun v => ¬ selected.val (owner v)))
      (subtypeListing heads selected.val) (subtypeListing heads (fun i => ¬ selected.val i))
      (selectedHeaderOwner owner selected.val) (complementHeaderOwner owner selected.val)
      (invariantSubsetPermutation tail (ownerPullbackInvariantPredicate owner tail head commutes selected))
      (invariantSubsetPermutation tail (complementInvariantPredicate tail (ownerPullbackInvariantPredicate owner tail head commutes selected)))
      (invariantSubsetPermutation head selected) (invariantSubsetPermutation head (complementInvariantPredicate head selected)) pool)

theorem equivariant_sink_coreach_factor_sum (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P)
    (commutes : ∀ v, owner (tail.forward v) = head.forward (owner v)) :
    finiteCardinality ⟨equivariantReachableSinkPoolHeaderGraphListing pools tails heads owner tail head pool⟩ =
      ((invariantPredicateListing heads head).elements.map (fun selected =>
        equivariantSelectedCoReachSinkFactor pools tails heads owner tail head pool commutes selected)).sum :=
  (equivariant_sink_pool_exact_coreached_sum pools tails heads owner tail head pool commutes).trans
    (congrArg List.sum (List.map_congr_left (fun selected _ =>
      equivariant_selected_coreach_sink_factor_count pools tails heads owner tail head pool commutes selected)))

def equivariantFullCoReachSinkLabels (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P) :
    LabelIso (EquivariantExactCoReachSinkPoolHeaderGraph owner tail head pool (allInvariantPredicate head))
      (EquivariantCoReachSinkPoolHeaderGraph owner tail head pool) where
  forward graph := ⟨graph.val, fun i => (graph.property i).mpr True.intro⟩
  backward graph := ⟨graph.val, fun i => ⟨fun _ => True.intro, fun _ => graph.property i⟩⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

theorem equivariant_full_coreached_header_count (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P) :
    finiteCardinality ⟨equivariantExactCoReachSinkPoolHeaderGraphListing pools tails heads owner tail head pool
      (allInvariantPredicate head)⟩ =
      finiteCardinality ⟨equivariantCoReachSinkPoolHeaderGraphListing pools tails heads owner tail head pool⟩ := by
  let labels := equivariantFullCoReachSinkLabels owner tail head pool
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem equivariant_full_coreached_factor_count (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P)
    (commutes : ∀ v, owner (tail.forward v) = head.forward (owner v)) :
    equivariantSelectedCoReachSinkFactor pools tails heads owner tail head pool commutes (allInvariantPredicate head) =
      finiteCardinality ⟨equivariantCoReachSinkPoolHeaderGraphListing pools tails heads owner tail head pool⟩ :=
  (equivariant_selected_coreach_sink_factor_count pools tails heads owner tail head pool commutes (allInvariantPredicate head)).symm.trans
    (equivariant_full_coreached_header_count pools tails heads owner tail head pool)

end ReducibleFlow.Formal

