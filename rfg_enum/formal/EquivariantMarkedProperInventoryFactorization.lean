module
public import EquivariantMarkedReachabilityKernel

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

noncomputable def equivariantMarkedProperFactorWeight (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (inventory : Nat → Nat)
    (partition : EquivariantSaturatedMarkedSinkPartition permutation marked) : Int :=
  if PartitionBlockOrbitInventory vertices partition.val = inventory then
    equivariantSaturatedSinkPartitionSign vertices partition *
      ((EquivariantPartitionRegionNumber vertices partition.val *
        ((subtypeListing (invariantPredicateListing (quotientListing vertices partition.val.val)
          (equivariantPartitionBlockPermutation partition.val))
          (fun support => support ≠ allInvariantPredicate (equivariantPartitionBlockPermutation partition.val))).elements.map
          (fun support => equivariantSelectedMarkedReachableFactor pools vertices (quotientListing vertices partition.val.val)
            (Quotient.mk partition.val.val)
            (equivariantPartitionBlockSelection partition.val marked partition.property).val
            permutation (equivariantPartitionBlockPermutation partition.val) poolPermutation (fun _ => rfl) support.val)).sum : Nat) : Int)
  else 0

theorem equivariant_marked_proper_factor_weight_exact (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (inventory : Nat → Nat)
    (partition : EquivariantSaturatedMarkedSinkPartition permutation marked) :
    equivariantSignedMarkedPartitionWeight vertices permutation marked
      (fun part => EquivariantSaturatedProperMarkedPoolGraph part poolPermutation)
      (equivariantSaturatedProperMarkedPoolGraphListing pools poolPermutation vertices) inventory partition =
      equivariantMarkedProperFactorWeight pools poolPermutation vertices permutation marked inventory partition := by
  unfold equivariantSignedMarkedPartitionWeight equivariantMarkedProperFactorWeight
  by_cases same : PartitionBlockOrbitInventory vertices partition.val = inventory
  · rw [if_pos same, if_pos same]
    exact congrArg (fun number : Nat => equivariantSaturatedSinkPartitionSign vertices partition *
      ((EquivariantPartitionRegionNumber vertices partition.val * number : Nat) : Int))
      (equivariant_proper_marked_pool_factor_sum pools vertices (quotientListing vertices partition.val.val)
        (Quotient.mk partition.val.val)
        (equivariantPartitionBlockSelection partition.val marked partition.property).val
        permutation (equivariantPartitionBlockPermutation partition.val) poolPermutation (fun _ => rfl))
  · rw [if_neg same, if_neg same]

/-- The proper-support term is expanded through the literal reached
subgraphs while retaining the complete inventory and the marked-block orbit sign. -/
theorem equivariant_marked_proper_inventory_factor_sum (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (inventory : Nat → Nat) :
    EquivariantMarkedProperInventoryNumber pools poolPermutation vertices permutation marked inventory =
      ((equivariantSaturatedMarkedSinkPartitionListing vertices permutation marked).elements.map
        (equivariantMarkedProperFactorWeight pools poolPermutation vertices permutation marked inventory)).sum :=
  (equivariant_signed_marked_inventory_partition_sum vertices permutation marked
    (fun partition => EquivariantSaturatedProperMarkedPoolGraph partition poolPermutation)
    (equivariantSaturatedProperMarkedPoolGraphListing pools poolPermutation vertices) inventory).trans
    (congrArg List.sum (List.map_congr_left (fun partition _ =>
      equivariant_marked_proper_factor_weight_exact pools poolPermutation vertices permutation marked inventory partition)))

theorem equivariant_marked_reachable_inventory_factor_recurrence (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (inventory : Nat → Nat) :
    EquivariantMarkedReachableInventoryNumber pools poolPermutation vertices permutation marked inventory =
      EquivariantFixedMarkedSinkInventoryNumber vertices permutation marked inventory *
        (2 ^ OrbitInventoryEdgeKernel pools.elements.length vertices.elements.length
          (PermutationOrbitInventory pools poolPermutation) inventory : Nat) -
      ((equivariantSaturatedMarkedSinkPartitionListing vertices permutation marked).elements.map
        (equivariantMarkedProperFactorWeight pools poolPermutation vertices permutation marked inventory)).sum := by
  rw [equivariant_marked_reachable_inventory_subtraction,
    equivariant_marked_proper_inventory_factor_sum]

end ReducibleFlow.Formal

