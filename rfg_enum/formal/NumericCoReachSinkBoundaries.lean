module
public import NumericCoReachSinkVectorRecurrence
public import NumericEmptyInventoryTables

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w p
variable {V : Type u} {I : Type w} {P : Type p}

open Classical

def emptyEquivariantCoReachSinkPoolGraph (owner : V → I) (tail : LabelIso V V)
    (head : LabelIso I I) (pool : LabelIso P P) (empty : ∀ _ : I, False) :
    EquivariantCoReachSinkPoolHeaderGraph owner tail head pool :=
  ⟨(emptyEquivariantReachablePoolHeaderGraph owner tail head pool empty,
    ⟨fun _ => False, fun _ => Iff.rfl⟩), fun i => False.elim (empty i)⟩

theorem equivariant_coreach_sink_pool_empty_count (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P) (empty : ∀ _ : I, False) :
    finiteCardinality ⟨equivariantCoReachSinkPoolHeaderGraphListing pools tails heads owner tail head pool⟩ = 1 := by
  apply finite_listing_unique_cardinality
    (equivariantCoReachSinkPoolHeaderGraphListing pools tails heads owner tail head pool)
    (emptyEquivariantCoReachSinkPoolGraph owner tail head pool empty)
  intro graph
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      funext tail head
      exact False.elim (empty head)
    · funext pool head
      exact False.elim (empty head)
  · apply Subtype.ext
    funext v
    exact False.elim (empty (owner v))

theorem equivariant_coreach_sink_inventory_empty_count (pools : FiniteListing P) (pool : LabelIso P P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (empty : ∀ _ : V, False) (inventory : Nat → Nat) :
    EquivariantCoReachSinkInventoryNumber pools pool vertices permutation inventory =
      if inventory = emptyEquivariantInventory then 1 else 0 := by
  classical
  rw [equivariant_coreach_sink_inventory_decorated_partition_sum, empty_equivariant_partition_listing vertices permutation empty]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [partition_block_orbit_inventory_empty vertices _ empty, equivariant_partition_region_empty_count vertices _ empty]
  unfold EquivariantPartitionCoReachSinkCoreNumber
  rw [equivariant_coreach_sink_pool_empty_count pools vertices
    (quotientListing vertices (emptyEquivariantPartition permutation empty).val) _ permutation _ pool
    (empty_setoid_quotient empty (emptyEquivariantPartition permutation empty).val)]
  simp only [Nat.one_mul]
  by_cases same : inventory = emptyEquivariantInventory
  · rw [if_pos same, if_pos same.symm]
  · rw [if_neg same, if_neg (Ne.symm same)]

theorem numeric_equivariant_coreach_sink_table_empty (pools profile : NumericCycleProfile)
    (zero : numericCycleProfileWeight profile = 0) (inventory : Nat → Nat) :
    numericEquivariantCoReachSinkTable pools profile inventory = if inventory = emptyEquivariantInventory then 1 else 0 :=
  equivariant_coreach_sink_inventory_empty_count _ _ _ _ (numeric_cycle_profile_zero_weight_empty profile zero) inventory

theorem numeric_equivariant_coreach_sink_table_outside_support (pools profile : NumericCycleProfile)
    (inventory : Nat → Nat) (outside : inventory ∉ numericInventorySupport profile) :
    numericEquivariantCoReachSinkTable pools profile inventory = 0 :=
  equivariant_coreach_sink_inventory_outside_support _ _ _ _ inventory outside

theorem numeric_coreached_convolution_full_selected (pools selected remainder : NumericCycleProfile)
    (zero : numericCycleProfileWeight remainder = 0) (inventory : Nat → Nat) :
    numericCoReachedInventoryConvolution pools selected remainder inventory = 0 := by
  unfold numericCoReachedInventoryConvolution
  apply numeric_inventory_sum_zero_weights selected
  intro leftInventory
  apply numeric_inventory_sum_zero_weights remainder
  intro rightInventory
  unfold numericCoReachedInventoryCoefficient
  rw [if_pos zero, Int.mul_zero]

theorem equivariant_partition_inventory_nonempty (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (nonempty : Nonempty V) :
    PartitionBlockOrbitInventory vertices partition ≠ emptyEquivariantInventory := by
  intro same
  have counted := equivariant_partition_orbit_count_inventory vertices partition
  rw [same, nat_prefix_sum_empty_equivariant_inventory] at counted
  have none := List.length_eq_zero_iff.mp counted
  let vertex := Classical.choice nonempty
  let orbit : PermutationOrbit (equivariantPartitionBlockPermutation partition) :=
    Quotient.mk _ (Quotient.mk partition.val vertex)
  have member := (equivariantPartitionBlockOrbitListing vertices partition).complete orbit
  rw [none] at member
  cases member

theorem numeric_reachable_empty_inventory_positive (pools profile : NumericCycleProfile)
    (positive : 0 < numericCycleProfileWeight profile) :
    numericEquivariantReachableTable pools profile emptyEquivariantInventory = 0 := by
  apply numeric_equivariant_reachable_table_outside_support pools profile emptyEquivariantInventory
  intro member
  obtain ⟨partition, same⟩ := (numeric_inventory_mem_support profile emptyEquivariantInventory).mp member
  exact equivariant_partition_inventory_nonempty (numericCycleProfileVertexListing profile) partition
    (numeric_cycle_profile_vertices_nonempty profile positive) same

/-- Empty complementary block inventories make zero contributions.
This justifies the nonempty right-inventory guard in the displayed
E recurrence, rather than silently dropping a represented fiber. -/
theorem numeric_coreached_empty_right_inventory_term (pools selected remainder : NumericCycleProfile)
    (inventory leftInventory : Nat → Nat) :
    (numericEquivariantCoReachSinkTable pools selected leftInventory : Int) *
      (numericEquivariantReachableTable (numericCycleProfileSum pools selected) remainder emptyEquivariantInventory : Int) *
      numericCoReachedInventoryCoefficient selected remainder inventory leftInventory emptyEquivariantInventory = 0 := by
  by_cases zero : numericCycleProfileWeight remainder = 0
  · unfold numericCoReachedInventoryCoefficient
    rw [if_pos zero, Int.mul_zero]
  · rw [numeric_reachable_empty_inventory_positive (numericCycleProfileSum pools selected) remainder (by omega),
      Int.natCast_zero, Int.mul_zero, Int.zero_mul]

end ReducibleFlow.Formal

