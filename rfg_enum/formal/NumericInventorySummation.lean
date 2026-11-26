module
public import EmptyFixedHeaderRegionCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

variable {V : Type}

abbrev NumericInventorySupport (profile : NumericCycleProfile) :=
  EquivariantPartitionInventorySupport (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)

noncomputable def numericInventorySupportListing (profile : NumericCycleProfile) :
    FiniteListing (NumericInventorySupport profile) :=
  equivariantPartitionInventorySupportListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)

noncomputable def numericInventorySum (profile : NumericCycleProfile) (weight : (Nat → Nat) → Int) : Int :=
  ((numericInventorySupportListing profile).elements.map (fun inventory => weight inventory.val)).sum

theorem numeric_inventory_sum_model (vertices : FiniteListing V) (permutation : LabelIso V V)
    (profile : NumericCycleProfile) (same : PermutationOrbitInventory vertices permutation = profile.multiplicity)
    (weight : (Nat → Nat) → Int) :
    ((equivariantPartitionInventorySupportListing vertices permutation).elements.map
      (fun inventory => weight inventory.val)).sum = numericInventorySum profile weight := by
  let labels := numericCycleProfileSourceLabels vertices permutation profile same
  let commutes := numeric_cycle_profile_source_labels_commutes vertices permutation profile same
  let inventories := equivariantInventorySupportRelabelLabels vertices (numericCycleProfileVertexListing profile)
    labels permutation (numericCycleProfilePermutation profile) commutes
  exact weighted_sum_relabel_integer (equivariantPartitionInventorySupportListing vertices permutation)
    (numericInventorySupportListing profile) inventories (fun inventory => weight inventory.val)
    (fun inventory => weight inventory.val) (fun _ => rfl)

theorem actual_numeric_inventory_sum_model (vertices : FiniteListing V) (permutation : LabelIso V V)
    (weight : (Nat → Nat) → Int) :
    ((equivariantPartitionInventorySupportListing vertices permutation).elements.map
      (fun inventory => weight inventory.val)).sum =
        numericInventorySum (actualPermutationNumericProfile vertices permutation) weight :=
  numeric_inventory_sum_model vertices permutation _ rfl weight

theorem numeric_inventory_sum_profile_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) (weight : (Nat → Nat) → Int) :
    numericInventorySum first weight = numericInventorySum second weight :=
  numeric_inventory_sum_model (numericCycleProfileVertexListing first) (numericCycleProfilePermutation first)
    second ((numeric_cycle_profile_permutation_inventory first).trans same) weight

theorem numeric_inventory_sum_support_map (profile : NumericCycleProfile) (weight : (Nat → Nat) → Int) :
    numericInventorySum profile weight = ((numericInventorySupport profile).map weight).sum := by
  simp only [numericInventorySum, numericInventorySupport, equivariantInventorySupport, List.map_map]
  rfl

theorem numeric_inventory_sum_empty (profile : NumericCycleProfile) (zero : numericCycleProfileWeight profile = 0)
    (weight : (Nat → Nat) → Int) : numericInventorySum profile weight = weight emptyEquivariantInventory := by
  rw [numeric_inventory_sum_support_map, numeric_inventory_support_empty profile zero]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]

end ReducibleFlow.Formal

