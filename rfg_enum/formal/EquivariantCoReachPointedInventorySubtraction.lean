module
public import EquivariantSelectedCoReachPointedFactors
public import EquivariantReachableInventoryConfigurations

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

noncomputable def EquivariantPartitionCoReachPointedCoreNumber (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (exit : V) : Nat :=
  finiteCardinality ⟨equivariantCoReachPointedPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
    (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) pool (Quotient.mk partition.val exit)⟩

noncomputable def EquivariantPartitionProperPointedCoReachedCoreNumber (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (exit : V) : Nat :=
  finiteCardinality ⟨equivariantProperCoReachPointedPoolGraphListing pools vertices (quotientListing vertices partition.val)
    (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) pool (Quotient.mk partition.val exit)⟩

abbrev EquivariantCoReachPointedInventoryConfiguration (vertices : FiniteListing V)
    (permutation : LabelIso V V) (pool : LabelIso P P) (exit : V) (inventory : Nat → Nat) :=
  EquivariantHeaderInventoryConfiguration vertices permutation
    (fun partition => EquivariantCoReachPointedPoolHeaderGraph (Quotient.mk partition.val)
      permutation (equivariantPartitionBlockPermutation partition) pool (Quotient.mk partition.val exit)) inventory

noncomputable def equivariantCoReachPointedInventoryConfigurationListing (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (exit : V) (inventory : Nat → Nat) :
    FiniteListing (EquivariantCoReachPointedInventoryConfiguration vertices permutation pool exit inventory) :=
  equivariantHeaderInventoryConfigurationListing vertices permutation _
    (fun partition => equivariantCoReachPointedPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) pool (Quotient.mk partition.val exit)) inventory

/-- The F coefficient is the cardinality of literal invariant region
decorations whose reachable header graph co-reaches the exit's block. -/
noncomputable def EquivariantCoReachPointedInventoryNumber (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (exit : V) (inventory : Nat → Nat) : Nat :=
  finiteCardinality ⟨equivariantCoReachPointedInventoryConfigurationListing pools pool vertices permutation exit inventory⟩

abbrev EquivariantProperPointedCoReachedInventoryConfiguration (vertices : FiniteListing V)
    (permutation : LabelIso V V) (pool : LabelIso P P) (exit : V) (inventory : Nat → Nat) :=
  EquivariantHeaderInventoryConfiguration vertices permutation
    (fun partition => EquivariantProperCoReachPointedPoolGraph (Quotient.mk partition.val)
      permutation (equivariantPartitionBlockPermutation partition) pool (Quotient.mk partition.val exit)) inventory

noncomputable def equivariantProperPointedCoReachedInventoryConfigurationListing (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (exit : V) (inventory : Nat → Nat) :
    FiniteListing (EquivariantProperPointedCoReachedInventoryConfiguration vertices permutation pool exit inventory) :=
  equivariantHeaderInventoryConfigurationListing vertices permutation _
    (fun partition => equivariantProperCoReachPointedPoolGraphListing pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) pool (Quotient.mk partition.val exit)) inventory

noncomputable def EquivariantProperPointedCoReachedInventoryNumber (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (exit : V) (inventory : Nat → Nat) : Nat :=
  finiteCardinality ⟨equivariantProperPointedCoReachedInventoryConfigurationListing pools pool vertices permutation exit inventory⟩

theorem equivariant_coreach_pointed_inventory_decorated_partition_sum (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (exit : V) (inventory : Nat → Nat) :
    EquivariantCoReachPointedInventoryNumber pools pool vertices permutation exit inventory =
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        if PartitionBlockOrbitInventory vertices partition = inventory then
          EquivariantPartitionRegionNumber vertices partition *
            EquivariantPartitionCoReachPointedCoreNumber pools pool vertices partition exit else 0)).sum :=
  equivariant_header_inventory_configuration_count vertices permutation _
    (fun partition => equivariantCoReachPointedPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) pool (Quotient.mk partition.val exit)) inventory

theorem equivariant_proper_pointed_coreached_inventory_count_sum (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (exit : V) (inventory : Nat → Nat) :
    EquivariantProperPointedCoReachedInventoryNumber pools pool vertices permutation exit inventory =
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        if PartitionBlockOrbitInventory vertices partition = inventory then
          EquivariantPartitionRegionNumber vertices partition *
            EquivariantPartitionProperPointedCoReachedCoreNumber pools pool vertices partition exit else 0)).sum :=
  equivariant_header_inventory_configuration_count vertices permutation _
    (fun partition => equivariantProperCoReachPointedPoolGraphListing pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) pool (Quotient.mk partition.val exit)) inventory

theorem equivariant_partition_pointed_full_proper_count (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (exit : V) (fixed : permutation.forward exit = exit) :
    EquivariantPartitionReachableCoreNumber pools pool vertices partition =
      EquivariantPartitionCoReachPointedCoreNumber pools pool vertices partition exit +
        EquivariantPartitionProperPointedCoReachedCoreNumber pools pool vertices partition exit :=
  equivariant_pointed_pool_full_proper_count pools vertices (quotientListing vertices partition.val)
    (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) pool
    (fun _ => rfl) (Quotient.mk partition.val exit) (congrArg (Quotient.mk partition.val) fixed)

theorem equivariant_pointed_inventory_full_proper_count (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (exit : V) (fixed : permutation.forward exit = exit) (inventory : Nat → Nat) :
    EquivariantReachableInventoryNumber pools pool vertices permutation inventory =
      EquivariantCoReachPointedInventoryNumber pools pool vertices permutation exit inventory +
        EquivariantProperPointedCoReachedInventoryNumber pools pool vertices permutation exit inventory := by
  rw [equivariant_reachable_inventory_count_sum, equivariant_coreach_pointed_inventory_decorated_partition_sum,
    equivariant_proper_pointed_coreached_inventory_count_sum]
  refine (congrArg List.sum (List.map_congr_left ?_)).trans (sum_map_add_weights _ _ _)
  intro partition _
  by_cases same : PartitionBlockOrbitInventory vertices partition = inventory
  · rw [if_pos same, if_pos same, if_pos same,
      equivariant_partition_pointed_full_proper_count pools pool vertices partition exit fixed, Nat.mul_add]
  · rw [if_neg same, if_neg same, if_neg same, Nat.zero_add]

theorem equivariant_coreach_pointed_inventory_subtraction (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (exit : V) (fixed : permutation.forward exit = exit) (inventory : Nat → Nat) :
    (EquivariantCoReachPointedInventoryNumber pools pool vertices permutation exit inventory : Int) =
      (EquivariantReachableInventoryNumber pools pool vertices permutation inventory : Int) -
        (EquivariantProperPointedCoReachedInventoryNumber pools pool vertices permutation exit inventory : Int) := by
  have counted := congrArg (fun n : Nat => (n : Int))
    (equivariant_pointed_inventory_full_proper_count pools pool vertices permutation exit fixed inventory)
  rw [Int.natCast_add] at counted
  omega

end ReducibleFlow.Formal

