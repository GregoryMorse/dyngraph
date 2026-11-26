module
public import ArithmeticInventorySummation
public import NumericMarkedReturnCoreCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u}

open Classical

noncomputable def equivariantMarkedInventorySupportList (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marks : InvariantPredicate permutation) : List (Nat → Nat) :=
  (equivariantMarkedPartitionInventorySupportListing vertices permutation marks).elements.map Subtype.val

theorem equivariant_marked_inventory_mem_saturated_support (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marks : InvariantPredicate permutation) (inventory : Nat → Nat) :
    inventory ∈ equivariantMarkedInventorySupportList vertices permutation marks ↔
      ∃ partition : EquivariantSaturatedMarkedSinkPartition permutation marks,
        PartitionBlockOrbitInventory vertices partition.val = inventory := by
  constructor
  · intro member
    obtain ⟨represented, _, same⟩ := List.mem_map.mp member
    obtain ⟨partition, tagged⟩ := represented.property
    exact ⟨partition, tagged.trans same⟩
  · rintro ⟨partition, same⟩
    let represented : EquivariantMarkedPartitionInventorySupport vertices permutation marks :=
      ⟨inventory, ⟨partition, same⟩⟩
    exact List.mem_map.mpr ⟨represented,
      (equivariantMarkedPartitionInventorySupportListing vertices permutation marks).complete represented, rfl⟩

theorem equivariant_signed_marked_inventory_outside_saturated_support (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marks : InvariantPredicate permutation)
    (headers : EquivariantSaturatedMarkedSinkPartition permutation marks → Type w)
    (headerListings : ∀ partition, FiniteListing (headers partition)) (inventory : Nat → Nat)
    (outside : inventory ∉ equivariantMarkedInventorySupportList vertices permutation marks) :
    EquivariantSignedMarkedInventoryNumber vertices permutation marks headers headerListings inventory = 0 := by
  rw [equivariant_signed_marked_inventory_partition_sum]
  refine (congrArg List.sum (List.map_congr_left ?_)).trans (sum_map_zero_integer _)
  intro partition _
  unfold equivariantSignedMarkedPartitionWeight
  apply if_neg
  intro same
  exact outside ((equivariant_marked_inventory_mem_saturated_support vertices permutation marks inventory).mpr
    ⟨partition, same⟩)

noncomputable def numericMarkedSaturatedInventorySupportList (unmarked marked : NumericCycleProfile) :
    List (Nat → Nat) :=
  (numericMarkedSaturatedInventorySupportListing unmarked marked).elements.map Subtype.val

theorem numeric_marked_inventory_mem_saturated_support (unmarked marked : NumericCycleProfile)
    (inventory : Nat → Nat) :
    inventory ∈ numericMarkedSaturatedInventorySupportList unmarked marked ↔
      ∃ partition : EquivariantSaturatedMarkedSinkPartition (numericMarkedProfilePermutation unmarked marked)
          (numericMarkedProfileMarks unmarked marked),
        PartitionBlockOrbitInventory (numericMarkedProfileVertexListing unmarked marked) partition.val = inventory :=
  equivariant_marked_inventory_mem_saturated_support _ _ _ inventory

theorem numeric_marked_saturated_inventory_support_candidates (unmarked marked : NumericCycleProfile)
    (inventory : Nat → Nat) (member : inventory ∈ numericMarkedSaturatedInventorySupportList unmarked marked) :
    inventory ∈ arithmeticInventoryCandidates (numericCycleProfileWeight unmarked + numericCycleProfileWeight marked) := by
  obtain ⟨partition, same⟩ := (numeric_marked_inventory_mem_saturated_support unmarked marked inventory).mp member
  obtain ⟨size, bounded, parts, exactInventory⟩ :=
    partition_block_inventory_integer_partition_bound (numericMarkedProfileVertexListing unmarked marked) partition.val
  rw [numeric_marked_profile_vertex_weight] at bounded
  exact (arithmetic_inventory_candidates_mem_iff _ inventory).mpr
    ⟨size, bounded, parts, exactInventory.trans same⟩

theorem numeric_marked_saturated_inventory_support_nodup (unmarked marked : NumericCycleProfile) :
    (numericMarkedSaturatedInventorySupportList unmarked marked).Nodup := by
  change ((numericMarkedSaturatedInventorySupportListing unmarked marked).elements.map
    (fun inventory : NumericMarkedSaturatedInventorySupport unmarked marked => inventory.val)).Nodup
  apply nodup_map_on (numericMarkedSaturatedInventorySupportListing unmarked marked).nodup
  intro first _ second _ same
  exact Subtype.ext same

theorem numeric_marked_acyclic_table_outside_saturated_support (unmarked marked : NumericCycleProfile)
    (inventory : Nat → Nat)
    (outside : inventory ∉ numericMarkedSaturatedInventorySupportList unmarked marked) :
    numericEquivariantMarkedAcyclicTable unmarked marked inventory = 0 := by
  unfold numericEquivariantMarkedAcyclicTable
  rw [equivariant_fixed_marked_sink_inventory_signed_family]
  exact equivariant_signed_marked_inventory_outside_saturated_support _ _ _ _ _ inventory outside

theorem numeric_marked_reachable_table_outside_saturated_support (unmarked marked : NumericCycleProfile)
    (inventory : Nat → Nat)
    (outside : inventory ∉ numericMarkedSaturatedInventorySupportList unmarked marked) :
    numericEquivariantMarkedReachableTable unmarked marked inventory = 0 := by
  unfold numericEquivariantMarkedReachableTable EquivariantMarkedReachableInventoryNumber
  exact equivariant_signed_marked_inventory_outside_saturated_support
    (numericMarkedProfileVertexListing unmarked marked) (numericMarkedProfilePermutation unmarked marked)
    (numericMarkedProfileMarks unmarked marked)
    (fun partition => EquivariantSaturatedReachableMarkedPoolGraph partition sourceRootPoolPermutation)
    (equivariantSaturatedReachableMarkedPoolGraphListing unitListing sourceRootPoolPermutation
      (numericMarkedProfileVertexListing unmarked marked)) inventory outside

theorem numeric_marked_saturated_inventory_sum_support_list (unmarked marked : NumericCycleProfile)
    (weight : (Nat → Nat) → Int) :
    numericMarkedSaturatedInventorySum unmarked marked weight =
      ((numericMarkedSaturatedInventorySupportList unmarked marked).map weight).sum := by
  change ((numericMarkedSaturatedInventorySupportListing unmarked marked).elements.map
    (fun inventory => weight inventory.val)).sum =
      (((numericMarkedSaturatedInventorySupportListing unmarked marked).elements.map Subtype.val).map weight).sum
  rw [List.map_map]
  rfl

theorem numeric_marked_saturated_inventory_sum_arithmetic (unmarked marked : NumericCycleProfile)
    (weight : (Nat → Nat) → Int)
    (outsideZero : ∀ inventory, inventory ∉ numericMarkedSaturatedInventorySupportList unmarked marked →
      weight inventory = 0) :
    numericMarkedSaturatedInventorySum unmarked marked weight =
      arithmeticInventorySum (numericCycleProfileWeight unmarked + numericCycleProfileWeight marked) weight :=
  (numeric_marked_saturated_inventory_sum_support_list unmarked marked weight).trans
    (integer_sum_complete_superset (numericMarkedSaturatedInventorySupportList unmarked marked)
      (arithmeticInventoryCandidates (numericCycleProfileWeight unmarked + numericCycleProfileWeight marked))
      (numeric_marked_saturated_inventory_support_nodup unmarked marked) (arithmetic_inventory_candidates_nodup _)
      (numeric_marked_saturated_inventory_support_candidates unmarked marked) weight
      (fun inventory _ outside => outsideZero inventory outside))

theorem numeric_marked_acyclic_inventory_sum_arithmetic (unmarked marked : NumericCycleProfile) :
    numericMarkedSaturatedInventorySum unmarked marked (numericEquivariantMarkedAcyclicTable unmarked marked) =
      arithmeticInventorySum (numericCycleProfileWeight unmarked + numericCycleProfileWeight marked)
        (numericEquivariantMarkedAcyclicTable unmarked marked) :=
  numeric_marked_saturated_inventory_sum_arithmetic unmarked marked _
    (numeric_marked_acyclic_table_outside_saturated_support unmarked marked)

theorem numeric_marked_reachable_inventory_sum_arithmetic (unmarked marked : NumericCycleProfile) :
    numericMarkedSaturatedInventorySum unmarked marked (numericEquivariantMarkedReachableTable unmarked marked) =
      arithmeticInventorySum (numericCycleProfileWeight unmarked + numericCycleProfileWeight marked)
        (numericEquivariantMarkedReachableTable unmarked marked) :=
  numeric_marked_saturated_inventory_sum_arithmetic unmarked marked _
    (numeric_marked_reachable_table_outside_saturated_support unmarked marked)

theorem numeric_marked_return_core_arithmetic (unmarked marked : NumericCycleProfile) :
    numericMarkedReturnCoreTable unmarked marked =
      arithmeticInventorySum (numericCycleProfileWeight unmarked + numericCycleProfileWeight marked)
        (numericEquivariantMarkedReachableTable unmarked marked) :=
  numeric_marked_reachable_inventory_sum_arithmetic unmarked marked

end ReducibleFlow.Formal

