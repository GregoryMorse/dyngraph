module
public import NumericInventoryFiniteSupport
public import EmptyMassAssembly

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def emptyEquivariantInventory : Nat → Nat := fun _ => 0

def emptyEquivariantPartition (permutation : LabelIso V V) (empty : ∀ _ : V, False) :
    EquivariantSetPartition permutation :=
  ⟨⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩,
    fun v _ => False.elim (empty v)⟩

theorem empty_equivariant_partition_unique (permutation : LabelIso V V) (empty : ∀ _ : V, False)
    (partition : EquivariantSetPartition permutation) : partition = emptyEquivariantPartition permutation empty := by
  apply Subtype.ext
  apply partition_ext
  intro v _
  exact False.elim (empty v)

theorem empty_equivariant_partition_listing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (empty : ∀ _ : V, False) :
    (equivariantSetPartitionListing vertices permutation).elements = [emptyEquivariantPartition permutation empty] :=
  finite_listing_unique _ _ (empty_equivariant_partition_unique permutation empty)

theorem permutation_orbit_inventory_empty (vertices : FiniteListing V) (permutation : LabelIso V V)
    (empty : ∀ _ : V, False) : PermutationOrbitInventory vertices permutation = emptyEquivariantInventory := by
  have orbits := finite_listing_empty (permutationOrbitListing vertices permutation)
    (empty_setoid_quotient empty (permutationOrbitSetoid permutation))
  funext length
  unfold PermutationOrbitInventory
  rw [orbits]
  rfl

theorem partition_block_orbit_inventory_empty (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (empty : ∀ _ : V, False) :
    PartitionBlockOrbitInventory vertices partition = emptyEquivariantInventory :=
  permutation_orbit_inventory_empty (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition) (empty_setoid_quotient empty partition.val)

/-- The empty carrier has exactly one represented inventory, not merely
an upper bound on its support. -/
theorem equivariant_inventory_support_empty (vertices : FiniteListing V) (permutation : LabelIso V V)
    (empty : ∀ _ : V, False) : equivariantInventorySupport vertices permutation = [emptyEquivariantInventory] := by
  let point : EquivariantPartitionInventorySupport vertices permutation :=
    ⟨emptyEquivariantInventory, ⟨emptyEquivariantPartition permutation empty,
      partition_block_orbit_inventory_empty vertices _ empty⟩⟩
  have unique : ∀ other : EquivariantPartitionInventorySupport vertices permutation, other = point := by
    intro other
    obtain ⟨partition, same⟩ := other.property
    exact Subtype.ext (same.symm.trans (partition_block_orbit_inventory_empty vertices partition empty))
  have single := finite_listing_unique (equivariantPartitionInventorySupportListing vertices permutation) point unique
  unfold equivariantInventorySupport
  rw [single]
  rfl

theorem equivariant_empty_inventory_mem_support (vertices : FiniteListing V) (permutation : LabelIso V V)
    (empty : ∀ _ : V, False) (inventory : Nat → Nat) :
    inventory ∈ equivariantInventorySupport vertices permutation ↔ inventory = emptyEquivariantInventory := by
  rw [equivariant_inventory_support_empty vertices permutation empty]
  exact List.mem_singleton

end ReducibleFlow.Formal

