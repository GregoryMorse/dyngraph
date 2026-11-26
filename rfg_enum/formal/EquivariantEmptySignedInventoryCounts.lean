module
public import EquivariantEmptyMarkedHeaderCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w p
variable {V : Type u} {P : Type p}

open Classical

def emptyEquivariantSaturatedMarkedPartition (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (empty : ∀ _ : V, False) :
    EquivariantSaturatedMarkedSinkPartition permutation selected :=
  ⟨emptyEquivariantPartition permutation empty, fun v _ => False.elim (empty v)⟩

theorem empty_equivariant_saturated_marked_partition_unique (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (empty : ∀ _ : V, False)
    (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) :
    partition = emptyEquivariantSaturatedMarkedPartition permutation selected empty :=
  Subtype.ext (empty_equivariant_partition_unique permutation empty partition.val)

theorem empty_equivariant_saturated_marked_partition_listing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (empty : ∀ _ : V, False) :
    (equivariantSaturatedMarkedSinkPartitionListing vertices permutation selected).elements =
      [emptyEquivariantSaturatedMarkedPartition permutation selected empty] :=
  finite_listing_unique _ _ (empty_equivariant_saturated_marked_partition_unique permutation selected empty)

theorem equivariant_saturated_sink_partition_empty_sign (vertices : FiniteListing V)
    {permutation : LabelIso V V} {selected : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) (empty : ∀ _ : V, False) :
    equivariantSaturatedSinkPartitionSign vertices partition = 1 := by
  have none := finite_listing_empty (equivariantPartitionBlockOrbitListing vertices partition.val)
    (empty_setoid_quotient (empty_setoid_quotient empty partition.val.val)
      (permutationOrbitSetoid (equivariantPartitionBlockPermutation partition.val)))
  unfold equivariantSaturatedSinkPartitionSign
  rw [none]
  exact alternating_sign_zero

/-- Empty signed configurations have unit sign and unit weight whenever
their empty header family has one member. -/
theorem equivariant_signed_marked_inventory_empty_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (headers : EquivariantSaturatedMarkedSinkPartition permutation selected → Type w)
    (headerListings : ∀ partition, FiniteListing (headers partition))
    (headerCounts : ∀ partition, finiteCardinality ⟨headerListings partition⟩ = 1)
    (empty : ∀ _ : V, False) (inventory : Nat → Nat) :
    EquivariantSignedMarkedInventoryNumber vertices permutation selected headers headerListings inventory =
      if inventory = emptyEquivariantInventory then 1 else 0 := by
  rw [equivariant_signed_marked_inventory_partition_sum,
    empty_equivariant_saturated_marked_partition_listing vertices permutation selected empty]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
  unfold equivariantSignedMarkedPartitionWeight
  rw [partition_block_orbit_inventory_empty vertices _ empty,
    equivariant_saturated_sink_partition_empty_sign vertices _ empty,
    equivariant_partition_region_empty_count vertices _ empty, headerCounts]
  simp only [Nat.one_mul, Int.natCast_one, Int.one_mul]
  by_cases same : inventory = emptyEquivariantInventory
  · rw [if_pos same, if_pos same.symm]
  · rw [if_neg same, if_neg (Ne.symm same)]

theorem equivariant_fixed_marked_sink_inventory_empty_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (empty : ∀ _ : V, False) (inventory : Nat → Nat) :
    EquivariantFixedMarkedSinkInventoryNumber vertices permutation selected inventory =
      if inventory = emptyEquivariantInventory then 1 else 0 := by
  rw [equivariant_fixed_marked_sink_inventory_signed_family]
  exact equivariant_signed_marked_inventory_empty_count vertices permutation selected
    (fun partition => EquivariantSaturatedSinkHeaderGraph partition)
    (equivariantSaturatedSinkHeaderGraphListing vertices)
    (fun partition => equivariant_marked_sink_header_empty_count vertices
      (quotientListing vertices partition.val.val) _ _ permutation _
      (empty_setoid_quotient empty partition.val.val)) empty inventory

theorem equivariant_marked_pooled_inventory_empty_count (pools : FiniteListing P) (poolPermutation : LabelIso P P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (empty : ∀ _ : V, False) (inventory : Nat → Nat) :
    EquivariantMarkedPooledInventoryNumber pools poolPermutation vertices permutation selected inventory =
      if inventory = emptyEquivariantInventory then 1 else 0 :=
  equivariant_signed_marked_inventory_empty_count vertices permutation selected
    (fun partition => EquivariantSaturatedMarkedPoolGraph partition poolPermutation)
    (equivariantSaturatedMarkedPoolGraphListing pools poolPermutation vertices)
    (fun partition => equivariant_marked_pool_header_empty_count pools vertices
      (quotientListing vertices partition.val.val) _ _ permutation _ poolPermutation
      (empty_setoid_quotient empty partition.val.val)) empty inventory

theorem equivariant_marked_reachable_inventory_empty_count (pools : FiniteListing P) (poolPermutation : LabelIso P P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (empty : ∀ _ : V, False) (inventory : Nat → Nat) :
    EquivariantMarkedReachableInventoryNumber pools poolPermutation vertices permutation selected inventory =
      if inventory = emptyEquivariantInventory then 1 else 0 :=
  equivariant_signed_marked_inventory_empty_count vertices permutation selected
    (fun partition => EquivariantSaturatedReachableMarkedPoolGraph partition poolPermutation)
    (equivariantSaturatedReachableMarkedPoolGraphListing pools poolPermutation vertices)
    (fun partition => equivariant_reachable_marked_pool_header_empty_count pools vertices
      (quotientListing vertices partition.val.val) _ _ permutation _ poolPermutation
      (empty_setoid_quotient empty partition.val.val)) empty inventory

end ReducibleFlow.Formal

