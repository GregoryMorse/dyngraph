module
public import EquivariantPointedCoReachRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v p
variable {V : Type u} {I : Type v} {P : Type p}

open Classical

theorem equivariant_selected_pointed_coreached_header_count (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P)
    (commutes : ∀ v, owner (tail.forward v) = head.forward (owner v))
    (exit : I) (selected : InvariantPredicate head) (inside : selected.val exit) :
    finiteCardinality ⟨equivariantExactCoReachPointedPoolHeaderGraphListing pools tails heads owner tail head pool exit selected⟩ =
      finiteCardinality ⟨equivariantExactCoReachPointedPoolHeaderGraphListing pools
        (sumListing (subtypeListing tails (fun v => selected.val (owner v))) (subtypeListing tails (fun v => ¬ selected.val (owner v))))
        (sumListing (subtypeListing heads selected.val) (subtypeListing heads (fun i => ¬ selected.val i)))
        (Sum.map (selectedHeaderOwner owner selected.val) (complementHeaderOwner owner selected.val))
        ((invariantSubsetPermutation tail (ownerPullbackInvariantPredicate owner tail head commutes selected)).sum
          (invariantSubsetPermutation tail (complementInvariantPredicate tail (ownerPullbackInvariantPredicate owner tail head commutes selected))))
        ((invariantSubsetPermutation head selected).sum (invariantSubsetPermutation head (complementInvariantPredicate head selected)))
        pool (.inl ⟨exit, inside⟩) (coReachLayerLeftSupport (invariantSubsetPermutation head selected)
          (invariantSubsetPermutation head (complementInvariantPredicate head selected)))⟩ := by
  apply equivariant_exact_coreach_pointed_pool_count_relabel pools tails
    (sumListing (subtypeListing tails (fun v => selected.val (owner v)))
      (subtypeListing tails (fun v => ¬ selected.val (owner v)))) heads
    (sumListing (subtypeListing heads selected.val) (subtypeListing heads (fun i => ¬ selected.val i)))
    (predicateLabelIso (ownerPullbackInvariantPredicate owner tail head commutes selected).val)
    (predicateLabelIso selected.val) owner (Sum.map (selectedHeaderOwner owner selected.val) (complementHeaderOwner owner selected.val))
    (selected_header_owner_split_commutes owner selected.val) tail _ head _ pool
    (invariant_subset_split_commutes tail (ownerPullbackInvariantPredicate owner tail head commutes selected))
    (invariant_subset_split_commutes head selected) exit (.inl ⟨exit, inside⟩) _ selected _
    (predicate_split_left_source_required_iff selected.val)
  simp [predicateLabelIso, predicateSplit, inside]

/-- A support omitting the distinguished exit contributes zero. Otherwise
the remaining graph is fed by every selected tail, not just its headers. -/
noncomputable def equivariantSelectedCoReachPointedFactor (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P)
    (commutes : ∀ v, owner (tail.forward v) = head.forward (owner v))
    (exit : I) (selected : InvariantPredicate head) : Nat :=
  if inside : selected.val exit then
    let tailSelection := ownerPullbackInvariantPredicate owner tail head commutes selected
    let leftTail := invariantSubsetPermutation tail tailSelection
    let rightTail := invariantSubsetPermutation tail (complementInvariantPredicate tail tailSelection)
    let leftHead := invariantSubsetPermutation head selected
    let rightHead := invariantSubsetPermutation head (complementInvariantPredicate head selected)
    finiteCardinality ⟨equivariantCoReachPointedPoolHeaderGraphListing pools
      (subtypeListing tails (fun v => selected.val (owner v))) (subtypeListing heads selected.val)
      (selectedHeaderOwner owner selected.val) leftTail leftHead pool ⟨exit, inside⟩⟩ *
    finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing
      (sumListing pools (subtypeListing tails (fun v => selected.val (owner v))))
      (subtypeListing tails (fun v => ¬ selected.val (owner v))) (subtypeListing heads (fun i => ¬ selected.val i))
      (complementHeaderOwner owner selected.val) rightTail rightHead (pool.sum leftTail)⟩
  else 0

theorem equivariant_selected_coreach_pointed_factor_count (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P)
    (commutes : ∀ v, owner (tail.forward v) = head.forward (owner v))
    (exit : I) (selected : InvariantPredicate head) :
    finiteCardinality ⟨equivariantExactCoReachPointedPoolHeaderGraphListing pools tails heads owner tail head pool exit selected⟩ =
      equivariantSelectedCoReachPointedFactor pools tails heads owner tail head pool commutes exit selected := by
  by_cases inside : selected.val exit
  · rw [equivariantSelectedCoReachPointedFactor, dif_pos inside]
    exact (equivariant_selected_pointed_coreached_header_count pools tails heads owner tail head pool commutes exit selected inside).trans
      (equivariant_pointed_co_reach_layer_graph_count pools
        (subtypeListing tails (fun v => selected.val (owner v))) (subtypeListing tails (fun v => ¬ selected.val (owner v)))
        (subtypeListing heads selected.val) (subtypeListing heads (fun i => ¬ selected.val i))
        (selectedHeaderOwner owner selected.val) (complementHeaderOwner owner selected.val)
        (invariantSubsetPermutation tail (ownerPullbackInvariantPredicate owner tail head commutes selected))
        (invariantSubsetPermutation tail (complementInvariantPredicate tail (ownerPullbackInvariantPredicate owner tail head commutes selected)))
        (invariantSubsetPermutation head selected) (invariantSubsetPermutation head (complementInvariantPredicate head selected)) pool ⟨exit, inside⟩)
  · rw [equivariantSelectedCoReachPointedFactor, dif_neg inside]
    exact equivariant_exact_pointed_pool_missing_exit_zero pools tails heads owner tail head pool exit selected inside

theorem equivariant_pointed_coreach_factor_sum (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P)
    (commutes : ∀ v, owner (tail.forward v) = head.forward (owner v))
    (exit : I) (fixed : head.forward exit = exit) :
    finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing pools tails heads owner tail head pool⟩ =
      ((invariantPredicateListing heads head).elements.map (fun selected =>
        equivariantSelectedCoReachPointedFactor pools tails heads owner tail head pool commutes exit selected)).sum :=
  (equivariant_pointed_pool_exact_coreached_sum pools tails heads owner tail head pool commutes exit fixed).trans
    (congrArg List.sum (List.map_congr_left (fun selected _ =>
      equivariant_selected_coreach_pointed_factor_count pools tails heads owner tail head pool commutes exit selected)))

theorem equivariant_full_pointed_coreached_factor_count (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P)
    (commutes : ∀ v, owner (tail.forward v) = head.forward (owner v)) (exit : I) :
    equivariantSelectedCoReachPointedFactor pools tails heads owner tail head pool commutes exit (allInvariantPredicate head) =
      finiteCardinality ⟨equivariantCoReachPointedPoolHeaderGraphListing pools tails heads owner tail head pool exit⟩ :=
  (equivariant_selected_coreach_pointed_factor_count pools tails heads owner tail head pool commutes exit (allInvariantPredicate head)).symm.trans
    (equivariant_full_pointed_coreached_header_count pools tails heads owner tail head pool exit)

end ReducibleFlow.Formal

