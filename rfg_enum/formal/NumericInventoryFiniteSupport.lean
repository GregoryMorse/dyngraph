module
public import EquivariantInventoryFiniteSupport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

/-- Finite support for the ordinary numeric B/D/A tables. -/
noncomputable def numericInventorySupport (profile : NumericCycleProfile) : List (Nat → Nat) :=
  equivariantInventorySupport (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)

/-- Signed tables use the support of the combined marked/unmarked carrier. -/
noncomputable def numericMarkedInventorySupport (unmarked marked : NumericCycleProfile) : List (Nat → Nat) :=
  equivariantInventorySupport (numericMarkedProfileVertexListing unmarked marked)
    (numericMarkedProfilePermutation unmarked marked)

theorem numeric_inventory_mem_support (profile : NumericCycleProfile) (inventory : Nat → Nat) :
    inventory ∈ numericInventorySupport profile ↔
      ∃ partition : EquivariantSetPartition (numericCycleProfilePermutation profile),
        PartitionBlockOrbitInventory (numericCycleProfileVertexListing profile) partition = inventory :=
  equivariant_inventory_mem_support _ _ inventory

theorem numeric_marked_inventory_mem_support (unmarked marked : NumericCycleProfile) (inventory : Nat → Nat) :
    inventory ∈ numericMarkedInventorySupport unmarked marked ↔
      ∃ partition : EquivariantSetPartition (numericMarkedProfilePermutation unmarked marked),
        PartitionBlockOrbitInventory (numericMarkedProfileVertexListing unmarked marked) partition = inventory :=
  equivariant_inventory_mem_support _ _ inventory

theorem numeric_equivariant_block_table_outside_support (profile : NumericCycleProfile) (inventory : Nat → Nat)
    (outside : inventory ∉ numericInventorySupport profile) :
    numericEquivariantBlockTable profile inventory = 0 :=
  equivariant_decorated_inventory_outside_support _ _ inventory outside

theorem numeric_equivariant_acyclic_table_outside_support (profile : NumericCycleProfile) (inventory : Nat → Nat)
    (outside : inventory ∉ numericInventorySupport profile) :
    numericEquivariantAcyclicTable profile inventory = 0 :=
  equivariant_acyclic_inventory_outside_support _ _ inventory outside

theorem numeric_equivariant_reachable_table_outside_support (pools profile : NumericCycleProfile) (inventory : Nat → Nat)
    (outside : inventory ∉ numericInventorySupport profile) :
    numericEquivariantReachableTable pools profile inventory = 0 :=
  equivariant_reachable_inventory_outside_support _ _ _ _ inventory outside

theorem numeric_equivariant_marked_acyclic_table_outside_support (unmarked marked : NumericCycleProfile)
    (inventory : Nat → Nat) (outside : inventory ∉ numericMarkedInventorySupport unmarked marked) :
    numericEquivariantMarkedAcyclicTable unmarked marked inventory = 0 :=
  equivariant_fixed_marked_sink_inventory_outside_support _ _ _ inventory outside

theorem numeric_equivariant_marked_reachable_table_outside_support (unmarked marked : NumericCycleProfile)
    (inventory : Nat → Nat) (outside : inventory ∉ numericMarkedInventorySupport unmarked marked) :
    numericEquivariantMarkedReachableTable unmarked marked inventory = 0 :=
  equivariant_marked_reachable_inventory_outside_support unitListing sourceRootPoolPermutation _ _ _ inventory outside

end ReducibleFlow.Formal

