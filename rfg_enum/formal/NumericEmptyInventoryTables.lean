module
public import EquivariantEmptySignedInventoryCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

open Classical

def emptyNumericCycleProfile : NumericCycleProfile :=
  ⟨0, fun _ => 0, rfl, fun _ _ => rfl⟩

theorem empty_numeric_cycle_profile_vertices (vertex : NumericCycleProfileVertex emptyNumericCycleProfile) : False :=
  Fin.elim0 vertex.fst.snd

theorem empty_numeric_cycle_profile_weight : numericCycleProfileWeight emptyNumericCycleProfile = 0 := by
  have none := finite_listing_empty (numericCycleProfileVertexListing emptyNumericCycleProfile)
    empty_numeric_cycle_profile_vertices
  exact (numeric_cycle_profile_vertex_weight emptyNumericCycleProfile).symm.trans (by rw [none]; rfl)

theorem numeric_cycle_profile_zero_weight_empty (profile : NumericCycleProfile)
    (zero : numericCycleProfileWeight profile = 0) (vertex : NumericCycleProfileVertex profile) : False := by
  have none := List.length_eq_zero_iff.mp ((numeric_cycle_profile_vertex_weight profile).trans zero)
  have member := (numericCycleProfileVertexListing profile).complete vertex
  rw [none] at member
  cases member

theorem numeric_marked_profiles_zero_weight_empty (unmarked marked : NumericCycleProfile)
    (zero : numericCycleProfileWeight unmarked + numericCycleProfileWeight marked = 0)
    (vertex : NumericMarkedProfileVertex unmarked marked) : False := by
  have none := List.length_eq_zero_iff.mp ((numeric_marked_profile_vertex_weight unmarked marked).trans zero)
  have member := (numericMarkedProfileVertexListing unmarked marked).complete vertex
  rw [none] at member
  cases member

theorem numeric_inventory_support_empty (profile : NumericCycleProfile) (zero : numericCycleProfileWeight profile = 0) :
    numericInventorySupport profile = [emptyEquivariantInventory] :=
  equivariant_inventory_support_empty _ _ (numeric_cycle_profile_zero_weight_empty profile zero)

theorem numeric_marked_inventory_support_empty (unmarked marked : NumericCycleProfile)
    (zero : numericCycleProfileWeight unmarked + numericCycleProfileWeight marked = 0) :
    numericMarkedInventorySupport unmarked marked = [emptyEquivariantInventory] :=
  equivariant_inventory_support_empty _ _ (numeric_marked_profiles_zero_weight_empty unmarked marked zero)

theorem numeric_equivariant_block_table_empty (profile : NumericCycleProfile) (zero : numericCycleProfileWeight profile = 0)
    (inventory : Nat → Nat) :
    numericEquivariantBlockTable profile inventory = if inventory = emptyEquivariantInventory then 1 else 0 :=
  equivariant_decorated_inventory_empty_count _ _ (numeric_cycle_profile_zero_weight_empty profile zero) inventory

theorem numeric_equivariant_acyclic_table_empty (profile : NumericCycleProfile) (zero : numericCycleProfileWeight profile = 0)
    (inventory : Nat → Nat) :
    numericEquivariantAcyclicTable profile inventory = if inventory = emptyEquivariantInventory then 1 else 0 :=
  equivariant_acyclic_inventory_empty_count _ _ (numeric_cycle_profile_zero_weight_empty profile zero) inventory

theorem numeric_equivariant_reachable_table_empty (pools profile : NumericCycleProfile)
    (zero : numericCycleProfileWeight profile = 0) (inventory : Nat → Nat) :
    numericEquivariantReachableTable pools profile inventory = if inventory = emptyEquivariantInventory then 1 else 0 :=
  equivariant_reachable_inventory_empty_count _ _ _ _ (numeric_cycle_profile_zero_weight_empty profile zero) inventory

theorem numeric_equivariant_marked_acyclic_table_empty (unmarked marked : NumericCycleProfile)
    (zero : numericCycleProfileWeight unmarked + numericCycleProfileWeight marked = 0) (inventory : Nat → Nat) :
    numericEquivariantMarkedAcyclicTable unmarked marked inventory = if inventory = emptyEquivariantInventory then 1 else 0 :=
  equivariant_fixed_marked_sink_inventory_empty_count _ _ _
    (numeric_marked_profiles_zero_weight_empty unmarked marked zero) inventory

theorem numeric_equivariant_marked_reachable_table_empty (unmarked marked : NumericCycleProfile)
    (zero : numericCycleProfileWeight unmarked + numericCycleProfileWeight marked = 0) (inventory : Nat → Nat) :
    numericEquivariantMarkedReachableTable unmarked marked inventory = if inventory = emptyEquivariantInventory then 1 else 0 :=
  equivariant_marked_reachable_inventory_empty_count unitListing sourceRootPoolPermutation _ _ _
    (numeric_marked_profiles_zero_weight_empty unmarked marked zero) inventory

end ReducibleFlow.Formal

