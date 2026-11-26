module
public import EquivariantFixedMarkedSupportReindexing

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

noncomputable def equivariantMarkedSupportReachedWeight (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (inventory : Nat → Nat)
    (data : EquivariantFixedMarkedBlockSupport permutation marked) : Int :=
  if PartitionBlockOrbitInventory vertices data.fst.val = inventory then
    if data.snd = allInvariantPredicate (equivariantPartitionBlockPermutation data.fst.val) then 0 else
      equivariantSaturatedSinkPartitionSign vertices data.fst *
        (EquivariantPartitionRegionNumber vertices data.fst.val : Int) *
        (equivariantSelectedMarkedReachableFactor pools vertices (quotientListing vertices data.fst.val.val)
          (Quotient.mk data.fst.val.val)
          (equivariantPartitionBlockSelection data.fst.val marked data.fst.property).val
          permutation (equivariantPartitionBlockPermutation data.fst.val) poolPermutation (fun _ => rfl) data.snd : Int)
  else 0

theorem equivariant_marked_partition_proper_integer_sum (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} {marked : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation marked) :
    equivariantSaturatedSinkPartitionSign vertices partition *
      ((EquivariantPartitionRegionNumber vertices partition.val *
        finiteCardinality ⟨equivariantSaturatedProperMarkedPoolGraphListing pools poolPermutation vertices partition⟩ : Nat) : Int) =
      ((invariantPredicateListing (quotientListing vertices partition.val.val)
        (equivariantPartitionBlockPermutation partition.val)).elements.map (fun support =>
        if support = allInvariantPredicate (equivariantPartitionBlockPermutation partition.val) then 0 else
          equivariantSaturatedSinkPartitionSign vertices partition *
            (EquivariantPartitionRegionNumber vertices partition.val : Int) *
            (equivariantSelectedMarkedReachableFactor pools vertices (quotientListing vertices partition.val.val)
              (Quotient.mk partition.val.val)
              (equivariantPartitionBlockSelection partition.val marked partition.property).val
              permutation (equivariantPartitionBlockPermutation partition.val) poolPermutation (fun _ => rfl) support : Int))).sum := by
  let marks := invariantPredicateListing (quotientListing vertices partition.val.val)
    (equivariantPartitionBlockPermutation partition.val)
  let weight := fun support : InvariantPredicate (equivariantPartitionBlockPermutation partition.val) =>
    (equivariantSelectedMarkedReachableFactor pools vertices (quotientListing vertices partition.val.val)
      (Quotient.mk partition.val.val)
      (equivariantPartitionBlockSelection partition.val marked partition.property).val
      permutation (equivariantPartitionBlockPermutation partition.val) poolPermutation (fun _ => rfl) support : Int)
  let coefficient := equivariantSaturatedSinkPartitionSign vertices partition *
    (EquivariantPartitionRegionNumber vertices partition.val : Int)
  have counted := congrArg (fun number : Nat => (number : Int))
    (equivariant_proper_marked_pool_factor_sum pools vertices (quotientListing vertices partition.val.val)
      (Quotient.mk partition.val.val)
      (equivariantPartitionBlockSelection partition.val marked partition.property).val
      permutation (equivariantPartitionBlockPermutation partition.val) poolPermutation (fun _ => rfl))
  have cast := nat_inventory_sum_int_cast
    (subtypeListing marks (fun support => support ≠ allInvariantPredicate (equivariantPartitionBlockPermutation partition.val))).elements
    (fun support => equivariantSelectedMarkedReachableFactor pools vertices (quotientListing vertices partition.val.val)
      (Quotient.mk partition.val.val)
      (equivariantPartitionBlockSelection partition.val marked partition.property).val
      permutation (equivariantPartitionBlockPermutation partition.val) poolPermutation (fun _ => rfl) support.val)
  have masked := weighted_subtype_sum_integer marks
    (fun support => support ≠ allInvariantPredicate (equivariantPartitionBlockPermutation partition.val)) weight
  have multiplied := congrArg (fun number : Int => coefficient * number) (counted.trans (cast.trans masked))
  rw [Int.natCast_mul, ← Int.mul_assoc]
  refine multiplied.trans ((sum_map_mul_left_integer marks.elements coefficient
    (fun support => if support ≠ allInvariantPredicate (equivariantPartitionBlockPermutation partition.val)
      then weight support else 0)).symm.trans (congrArg List.sum (List.map_congr_left ?_)))
  intro support _
  by_cases full : support = allInvariantPredicate (equivariantPartitionBlockPermutation partition.val)
  · simp only [full, ne_eq, not_true_eq_false, if_false, if_true, Int.mul_zero]
  · simp only [full, ne_eq, not_false_eq_true, if_false, if_true, weight, coefficient]

theorem equivariant_marked_proper_inventory_block_support_sum (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (inventory : Nat → Nat) :
    EquivariantMarkedProperInventoryNumber pools poolPermutation vertices permutation marked inventory =
      ((equivariantFixedMarkedBlockSupportListing vertices permutation marked).elements.map
        (equivariantMarkedSupportReachedWeight pools poolPermutation vertices permutation marked inventory)).sum := by
  have rows := weighted_sigma_sum_integer (equivariantSaturatedMarkedSinkPartitionListing vertices permutation marked)
    (fun partition => invariantPredicateListing (quotientListing vertices partition.val.val)
      (equivariantPartitionBlockPermutation partition.val))
    (equivariantMarkedSupportReachedWeight pools poolPermutation vertices permutation marked inventory)
  refine (equivariant_signed_marked_inventory_partition_sum vertices permutation marked
    (fun partition => EquivariantSaturatedProperMarkedPoolGraph partition poolPermutation)
    (equivariantSaturatedProperMarkedPoolGraphListing pools poolPermutation vertices) inventory).trans
    ((congrArg List.sum (List.map_congr_left ?_)).trans rows.symm)
  intro partition _
  by_cases same : PartitionBlockOrbitInventory vertices partition.val = inventory
  · simp only [equivariantSignedMarkedPartitionWeight, equivariantMarkedSupportReachedWeight, if_pos same]
    exact equivariant_marked_partition_proper_integer_sum pools poolPermutation vertices partition
  · simp only [equivariantSignedMarkedPartitionWeight, equivariantMarkedSupportReachedWeight, if_neg same]
    exact (sum_map_zero_integer _).symm

noncomputable def equivariantSplitMarkedSupportReachedWeight (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (inventory : Nat → Nat)
    (data : EquivariantFixedMarkedSplitSupport permutation marked) : Int :=
  equivariantMarkedSupportReachedWeight pools poolPermutation vertices permutation marked inventory
    ((equivariantFixedMarkedBlockSupportSplitLabels permutation marked).backward data)

theorem equivariant_marked_proper_inventory_split_support_sum (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (inventory : Nat → Nat) :
    EquivariantMarkedProperInventoryNumber pools poolPermutation vertices permutation marked inventory =
      ((equivariantFixedMarkedSplitSupportListing vertices permutation marked).elements.map
        (equivariantSplitMarkedSupportReachedWeight pools poolPermutation vertices permutation marked inventory)).sum :=
  (equivariant_marked_proper_inventory_block_support_sum pools poolPermutation vertices permutation marked inventory).trans
    (equivariant_fixed_marked_split_support_integer_sum vertices permutation marked
      (equivariantMarkedSupportReachedWeight pools poolPermutation vertices permutation marked inventory))

theorem equivariant_marked_proper_inventory_support_sum (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (inventory : Nat → Nat) :
    EquivariantMarkedProperInventoryNumber pools poolPermutation vertices permutation marked inventory =
      ((invariantPredicateListing vertices permutation).elements.map (fun support =>
        ((equivariantSplitMarkedSinkPartitionListing vertices permutation marked support).elements.map (fun parts =>
          equivariantSplitMarkedSupportReachedWeight pools poolPermutation vertices permutation marked inventory ⟨support, parts⟩)).sum)).sum :=
  (equivariant_marked_proper_inventory_split_support_sum pools poolPermutation vertices permutation marked inventory).trans
    (weighted_sigma_sum_integer (invariantPredicateListing vertices permutation)
      (equivariantSplitMarkedSinkPartitionListing vertices permutation marked)
      (equivariantSplitMarkedSupportReachedWeight pools poolPermutation vertices permutation marked inventory))

theorem equivariant_marked_reachable_inventory_support_recurrence (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (inventory : Nat → Nat) :
    EquivariantMarkedReachableInventoryNumber pools poolPermutation vertices permutation marked inventory =
      EquivariantFixedMarkedSinkInventoryNumber vertices permutation marked inventory *
        (2 ^ OrbitInventoryEdgeKernel pools.elements.length vertices.elements.length
          (PermutationOrbitInventory pools poolPermutation) inventory : Nat) -
      ((invariantPredicateListing vertices permutation).elements.map (fun support =>
        ((equivariantSplitMarkedSinkPartitionListing vertices permutation marked support).elements.map (fun parts =>
          equivariantSplitMarkedSupportReachedWeight pools poolPermutation vertices permutation marked inventory ⟨support, parts⟩)).sum)).sum := by
  rw [equivariant_marked_reachable_inventory_subtraction, equivariant_marked_proper_inventory_support_sum]

end ReducibleFlow.Formal

