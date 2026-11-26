module
public import EquivariantAcyclicInventoryConvolution
public import NumericMarkedEquivariantTableValues

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p w
variable {V : Type u} {P : Type p}

open Classical

/-- A finite list of all block-orbit inventories represented by invariant
set partitions of the actual vertex permutation. -/
noncomputable def equivariantInventorySupport (vertices : FiniteListing V) (permutation : LabelIso V V) :
    List (Nat → Nat) :=
  (equivariantPartitionInventorySupportListing vertices permutation).elements.map Subtype.val

theorem equivariant_inventory_mem_support (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :
    inventory ∈ equivariantInventorySupport vertices permutation ↔
      ∃ partition : EquivariantSetPartition permutation, PartitionBlockOrbitInventory vertices partition = inventory := by
  constructor
  · intro member
    obtain ⟨represented, _, same⟩ := List.mem_map.mp member
    obtain ⟨partition, tagged⟩ := represented.property
    exact ⟨partition, tagged.trans same⟩
  · rintro ⟨partition, same⟩
    let represented : EquivariantPartitionInventorySupport vertices permutation := ⟨inventory, ⟨partition, same⟩⟩
    exact List.mem_map.mpr ⟨represented,
      (equivariantPartitionInventorySupportListing vertices permutation).complete represented, rfl⟩

theorem equivariant_inventory_outside_support_ne (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) (outside : inventory ∉ equivariantInventorySupport vertices permutation)
    (partition : EquivariantSetPartition permutation) :
    PartitionBlockOrbitInventory vertices partition ≠ inventory := by
  intro same
  exact outside ((equivariant_inventory_mem_support vertices permutation inventory).mpr ⟨partition, same⟩)

theorem equivariant_decorated_inventory_outside_support (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) (outside : inventory ∉ equivariantInventorySupport vertices permutation) :
    EquivariantDecoratedInventoryNumber vertices permutation inventory = 0 := by
  rw [equivariant_decorated_inventory_count_sum]
  refine (congrArg List.sum (List.map_congr_left ?_)).trans (sum_map_zero_weights _)
  intro partition _
  exact if_neg (equivariant_inventory_outside_support_ne vertices permutation inventory outside partition)

theorem equivariant_acyclic_inventory_outside_support (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) (outside : inventory ∉ equivariantInventorySupport vertices permutation) :
    EquivariantAcyclicInventoryNumber vertices permutation inventory = 0 := by
  rw [equivariant_acyclic_inventory_count_sum]
  refine (congrArg List.sum (List.map_congr_left ?_)).trans (sum_map_zero_weights _)
  intro partition _
  exact if_neg (equivariant_inventory_outside_support_ne vertices permutation inventory outside partition)

theorem equivariant_reachable_inventory_outside_support (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) (outside : inventory ∉ equivariantInventorySupport vertices permutation) :
    EquivariantReachableInventoryNumber pools poolPermutation vertices permutation inventory = 0 := by
  rw [equivariant_reachable_inventory_count_sum]
  refine (congrArg List.sum (List.map_congr_left ?_)).trans (sum_map_zero_weights _)
  intro partition _
  exact if_neg (equivariant_inventory_outside_support_ne vertices permutation inventory outside partition)

/-- The same finite support also bounds signed sums; cancellation does not
require a larger collection of inventories. -/
theorem equivariant_signed_marked_inventory_outside_support (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (headers : EquivariantSaturatedMarkedSinkPartition permutation selected → Type w)
    (headerListings : ∀ partition, FiniteListing (headers partition)) (inventory : Nat → Nat)
    (outside : inventory ∉ equivariantInventorySupport vertices permutation) :
    EquivariantSignedMarkedInventoryNumber vertices permutation selected headers headerListings inventory = 0 := by
  rw [equivariant_signed_marked_inventory_partition_sum]
  refine (congrArg List.sum (List.map_congr_left ?_)).trans (sum_map_zero_integer _)
  intro partition _
  unfold equivariantSignedMarkedPartitionWeight
  exact if_neg (equivariant_inventory_outside_support_ne vertices permutation inventory outside partition.val)

theorem equivariant_fixed_marked_sink_inventory_outside_support (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (inventory : Nat → Nat)
    (outside : inventory ∉ equivariantInventorySupport vertices permutation) :
    EquivariantFixedMarkedSinkInventoryNumber vertices permutation selected inventory = 0 := by
  rw [equivariant_fixed_marked_sink_inventory_signed_family]
  exact equivariant_signed_marked_inventory_outside_support vertices permutation selected
    (fun partition => EquivariantSaturatedSinkHeaderGraph partition)
    (equivariantSaturatedSinkHeaderGraphListing vertices) inventory outside

theorem equivariant_marked_pooled_inventory_outside_support (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat)
    (outside : inventory ∉ equivariantInventorySupport vertices permutation) :
    EquivariantMarkedPooledInventoryNumber pools poolPermutation vertices permutation selected inventory = 0 :=
  equivariant_signed_marked_inventory_outside_support vertices permutation selected _ _ inventory outside

theorem equivariant_marked_reachable_inventory_outside_support (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat)
    (outside : inventory ∉ equivariantInventorySupport vertices permutation) :
    EquivariantMarkedReachableInventoryNumber pools poolPermutation vertices permutation selected inventory = 0 :=
  equivariant_signed_marked_inventory_outside_support vertices permutation selected _ _ inventory outside

theorem equivariant_marked_proper_inventory_outside_support (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat)
    (outside : inventory ∉ equivariantInventorySupport vertices permutation) :
    EquivariantMarkedProperInventoryNumber pools poolPermutation vertices permutation selected inventory = 0 :=
  equivariant_signed_marked_inventory_outside_support vertices permutation selected _ _ inventory outside

end ReducibleFlow.Formal

