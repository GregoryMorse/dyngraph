module
public import EquivariantCoReachSinkInventoryCounting
public import EquivariantSelectedCoReachSinkFactors
public import EquivariantReachableHeaderRecurrence
public import EquivariantReachableInventoryConfigurations

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

noncomputable def EquivariantPartitionCoReachSinkCoreNumber (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) : Nat :=
  finiteCardinality ⟨equivariantCoReachSinkPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
    (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) pool⟩

abbrev EquivariantPartitionProperCoReachedGraph {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (pool : LabelIso P P) :=
  Sigma (fun selected : {selected : InvariantPredicate (equivariantPartitionBlockPermutation partition) //
      selected ≠ allInvariantPredicate (equivariantPartitionBlockPermutation partition)} =>
    EquivariantExactCoReachSinkPoolHeaderGraph (Quotient.mk partition.val) permutation
      (equivariantPartitionBlockPermutation partition) pool selected.val)

noncomputable def equivariantPartitionProperCoReachedGraphListing (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    FiniteListing (EquivariantPartitionProperCoReachedGraph partition pool) :=
  sigmaListing (subtypeListing (invariantPredicateListing (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition))
    (fun selected => selected ≠ allInvariantPredicate (equivariantPartitionBlockPermutation partition)))
    (fun selected => equivariantExactCoReachSinkPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) pool selected.val)

noncomputable def EquivariantPartitionProperCoReachedCoreNumber (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) : Nat :=
  finiteCardinality ⟨equivariantPartitionProperCoReachedGraphListing pools pool vertices partition⟩

abbrev EquivariantReachableSinkInventoryConfiguration (vertices : FiniteListing V)
    (permutation : LabelIso V V) (pool : LabelIso P P) (inventory : Nat → Nat) :=
  EquivariantHeaderInventoryConfiguration vertices permutation
    (fun partition => EquivariantReachableSinkPoolHeaderGraph (Quotient.mk partition.val)
      permutation (equivariantPartitionBlockPermutation partition) pool) inventory

noncomputable def equivariantReachableSinkInventoryConfigurationListing (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :
    FiniteListing (EquivariantReachableSinkInventoryConfiguration vertices permutation pool inventory) :=
  equivariantHeaderInventoryConfigurationListing vertices permutation _
    (fun partition => equivariantReachableSinkPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) pool) inventory

noncomputable def EquivariantReachableSinkInventoryNumber (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) : Nat :=
  finiteCardinality ⟨equivariantReachableSinkInventoryConfigurationListing pools pool vertices permutation inventory⟩

abbrev EquivariantProperCoReachedInventoryConfiguration (vertices : FiniteListing V)
    (permutation : LabelIso V V) (pool : LabelIso P P) (inventory : Nat → Nat) :=
  EquivariantHeaderInventoryConfiguration vertices permutation
    (fun partition => EquivariantPartitionProperCoReachedGraph partition pool) inventory

noncomputable def equivariantProperCoReachedInventoryConfigurationListing (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :
    FiniteListing (EquivariantProperCoReachedInventoryConfiguration vertices permutation pool inventory) :=
  equivariantHeaderInventoryConfigurationListing vertices permutation _
    (equivariantPartitionProperCoReachedGraphListing pools pool vertices) inventory

noncomputable def EquivariantProperCoReachedInventoryNumber (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) : Nat :=
  finiteCardinality ⟨equivariantProperCoReachedInventoryConfigurationListing pools pool vertices permutation inventory⟩

theorem equivariant_coreach_sink_inventory_decorated_partition_sum (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V) (inventory : Nat → Nat) :
    EquivariantCoReachSinkInventoryNumber pools pool vertices permutation inventory =
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        if PartitionBlockOrbitInventory vertices partition = inventory then
          EquivariantPartitionRegionNumber vertices partition *
            EquivariantPartitionCoReachSinkCoreNumber pools pool vertices partition else 0)).sum := by
  rw [equivariant_coreach_sink_inventory_partition_sum]
  exact congrArg List.sum (List.map_congr_left (fun partition _ => by
    by_cases same : PartitionBlockOrbitInventory vertices partition = inventory
    · rw [if_pos same, if_pos same, equivariant_partition_coreach_sink_assembly_count pools vertices partition pool]
      rfl
    · rw [if_neg same, if_neg same]))

theorem equivariant_reachable_sink_inventory_count_sum (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V) (inventory : Nat → Nat) :
    EquivariantReachableSinkInventoryNumber pools pool vertices permutation inventory =
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        if PartitionBlockOrbitInventory vertices partition = inventory then
          EquivariantPartitionRegionNumber vertices partition *
            finiteCardinality ⟨equivariantReachableSinkPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
              (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) pool⟩ else 0)).sum :=
  equivariant_header_inventory_configuration_count vertices permutation _
    (fun partition => equivariantReachableSinkPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) pool) inventory

theorem equivariant_proper_coreached_inventory_count_sum (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V) (inventory : Nat → Nat) :
    EquivariantProperCoReachedInventoryNumber pools pool vertices permutation inventory =
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        if PartitionBlockOrbitInventory vertices partition = inventory then
          EquivariantPartitionRegionNumber vertices partition *
            EquivariantPartitionProperCoReachedCoreNumber pools pool vertices partition else 0)).sum :=
  equivariant_header_inventory_configuration_count vertices permutation _
    (equivariantPartitionProperCoReachedGraphListing pools pool vertices) inventory

theorem equivariant_partition_sink_full_proper_count (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    finiteCardinality ⟨equivariantReachableSinkPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) pool⟩ =
      EquivariantPartitionCoReachSinkCoreNumber pools pool vertices partition +
        EquivariantPartitionProperCoReachedCoreNumber pools pool vertices partition := by
  have decomposed := equivariant_sink_pool_exact_coreached_sum pools vertices (quotientListing vertices partition.val)
    (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) pool (fun _ => rfl)
  rw [finite_listing_sum_remove_point (invariantPredicateListing (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition)) (allInvariantPredicate (equivariantPartitionBlockPermutation partition)),
    equivariant_full_coreached_header_count pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) pool] at decomposed
  let supports := subtypeListing (invariantPredicateListing (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition))
    (fun selected => selected ≠ allInvariantPredicate (equivariantPartitionBlockPermutation partition))
  have proper := cardinality_sigma supports (fun selected =>
    ⟨equivariantExactCoReachSinkPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) pool selected.val⟩)
    ⟨equivariantPartitionProperCoReachedGraphListing pools pool vertices partition⟩
  exact decomposed.trans (congrArg (fun count =>
    EquivariantPartitionCoReachSinkCoreNumber pools pool vertices partition + count) proper.symm)

theorem equivariant_sink_inventory_full_proper_count (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V) (inventory : Nat → Nat) :
    EquivariantReachableSinkInventoryNumber pools pool vertices permutation inventory =
      EquivariantCoReachSinkInventoryNumber pools pool vertices permutation inventory +
        EquivariantProperCoReachedInventoryNumber pools pool vertices permutation inventory := by
  rw [equivariant_reachable_sink_inventory_count_sum, equivariant_coreach_sink_inventory_decorated_partition_sum,
    equivariant_proper_coreached_inventory_count_sum]
  refine (congrArg List.sum (List.map_congr_left ?_)).trans (sum_map_add_weights _ _ _)
  intro partition _
  by_cases same : PartitionBlockOrbitInventory vertices partition = inventory
  · rw [if_pos same, if_pos same, if_pos same, equivariant_partition_sink_full_proper_count, Nat.mul_add]
  · rw [if_neg same, if_neg same, if_neg same, Nat.zero_add]

theorem equivariant_reachable_sink_inventory_mark_kernel (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V) (inventory : Nat → Nat) :
    EquivariantReachableSinkInventoryNumber pools pool vertices permutation inventory =
      EquivariantReachableInventoryNumber pools pool vertices permutation inventory *
        2 ^ (quotientListing vertices (permutationOrbitSetoid permutation)).elements.length := by
  rw [equivariant_reachable_sink_inventory_count_sum, equivariant_reachable_inventory_count_sum]
  refine (congrArg List.sum (List.map_congr_left ?_)).trans (sum_map_mul_right_nat _ _ _)
  intro partition _
  by_cases same : PartitionBlockOrbitInventory vertices partition = inventory
  · rw [if_pos same, if_pos same, equivariant_reachable_sink_pool_header_count pools vertices
      (quotientListing vertices partition.val) (Quotient.mk partition.val) permutation
      (equivariantPartitionBlockPermutation partition) pool, Nat.mul_assoc]
    rfl
  · rw [if_neg same, if_neg same, Nat.zero_mul]

/-- The actual E-type assembly coefficients satisfy subtraction of the
literal proper co-reaching-support population. The convolution identity
for that proper population is a separate graph-to-table obligation. -/
theorem equivariant_coreach_sink_inventory_subtraction (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V) (inventory : Nat → Nat) :
    (EquivariantCoReachSinkInventoryNumber pools pool vertices permutation inventory : Int) =
      (2 ^ (quotientListing vertices (permutationOrbitSetoid permutation)).elements.length : Nat) *
        (EquivariantReachableInventoryNumber pools pool vertices permutation inventory : Int) -
        (EquivariantProperCoReachedInventoryNumber pools pool vertices permutation inventory : Int) := by
  have counted := equivariant_sink_inventory_full_proper_count pools pool vertices permutation inventory
  rw [equivariant_reachable_sink_inventory_mark_kernel] at counted
  have integer := congrArg (fun n : Nat => (n : Int)) counted
  rw [Int.natCast_mul, Int.natCast_add] at integer
  rw [Int.mul_comm]
  omega

end ReducibleFlow.Formal

