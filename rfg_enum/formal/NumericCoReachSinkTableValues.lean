module
public import EquivariantCoReachSinkPoolSourceRelabeling
public import ActualPermutationNumericProfiles

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe p
variable {V : Type} {P : Type p}

/-- A numeric E-table cell counts an actual permutation-fixed
co-reaching assembly fiber on canonical cycle carriers. -/
noncomputable def numericEquivariantCoReachSinkTable (pools profile : NumericCycleProfile)
    (inventory : Nat → Nat) : Nat :=
  EquivariantCoReachSinkInventoryNumber (numericCycleProfileVertexListing pools) (numericCycleProfilePermutation pools)
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) inventory

theorem numeric_equivariant_coreach_sink_table_vertex_model (pools : NumericCycleProfile)
    (vertices : FiniteListing V) (permutation : LabelIso V V)
    (profile : NumericCycleProfile) (same : PermutationOrbitInventory vertices permutation = profile.multiplicity)
    (inventory : Nat → Nat) :
    EquivariantCoReachSinkInventoryNumber (numericCycleProfileVertexListing pools) (numericCycleProfilePermutation pools)
      vertices permutation inventory = numericEquivariantCoReachSinkTable pools profile inventory :=
  equivariant_coreach_sink_inventory_number_relabel (numericCycleProfileVertexListing pools) (numericCycleProfilePermutation pools)
    vertices (numericCycleProfileVertexListing profile) (numericCycleProfileSourceLabels vertices permutation profile same)
    permutation (numericCycleProfilePermutation profile)
    (numeric_cycle_profile_source_labels_commutes vertices permutation profile same) inventory

theorem numeric_equivariant_coreach_sink_table_model (pools : FiniteListing P) (pool : LabelIso P P)
    (poolProfile : NumericCycleProfile) (samePool : PermutationOrbitInventory pools pool = poolProfile.multiplicity)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation = profile.multiplicity) (inventory : Nat → Nat) :
    EquivariantCoReachSinkInventoryNumber pools pool vertices permutation inventory =
      numericEquivariantCoReachSinkTable poolProfile profile inventory :=
  (equivariant_coreach_sink_inventory_number_pool_relabel pools (numericCycleProfileVertexListing poolProfile)
    (numericCycleProfileSourceLabels pools pool poolProfile samePool) pool (numericCycleProfilePermutation poolProfile)
    (numeric_cycle_profile_source_labels_commutes pools pool poolProfile samePool) vertices permutation inventory).trans
      (numeric_equivariant_coreach_sink_table_vertex_model poolProfile vertices permutation profile same inventory)

theorem actual_equivariant_coreach_sink_table_numeric (pools : FiniteListing P) (pool : LabelIso P P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (inventory : Nat → Nat) :
    EquivariantCoReachSinkInventoryNumber pools pool vertices permutation inventory =
      numericEquivariantCoReachSinkTable (actualPermutationNumericProfile pools pool)
        (actualPermutationNumericProfile vertices permutation) inventory :=
  numeric_equivariant_coreach_sink_table_model pools pool (actualPermutationNumericProfile pools pool) rfl
    vertices permutation (actualPermutationNumericProfile vertices permutation) rfl inventory

theorem numeric_equivariant_coreach_sink_table_profile_invariant
    (firstPool secondPool first second : NumericCycleProfile)
    (samePool : firstPool.multiplicity = secondPool.multiplicity)
    (same : first.multiplicity = second.multiplicity) (inventory : Nat → Nat) :
    numericEquivariantCoReachSinkTable firstPool first inventory =
      numericEquivariantCoReachSinkTable secondPool second inventory :=
  numeric_equivariant_coreach_sink_table_model
    (numericCycleProfileVertexListing firstPool) (numericCycleProfilePermutation firstPool)
    secondPool ((numeric_cycle_profile_permutation_inventory firstPool).trans samePool)
    (numericCycleProfileVertexListing first) (numericCycleProfilePermutation first) second
    ((numeric_cycle_profile_permutation_inventory first).trans same) inventory

end ReducibleFlow.Formal

