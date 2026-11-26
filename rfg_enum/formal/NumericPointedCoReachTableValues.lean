module
public import EquivariantCoReachPointedPoolSourceRelabeling
public import ActualPermutationNumericProfiles
public import EquivariantSourceSinkRelabeling
public import NumericUnitCycleRemoval

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe p
variable {V : Type} {P : Type p}

/-- The second profile describes the vertices other than the fixed exit.
The exit itself is a separate fixed singleton, represented by `none`. -/
noncomputable def numericPointedCoReachTable (pools unmarked : NumericCycleProfile)
    (inventory : Nat → Nat) : Nat :=
  EquivariantCoReachPointedInventoryNumber (numericCycleProfileVertexListing pools)
    (numericCycleProfilePermutation pools) (optionListing (numericCycleProfileVertexListing unmarked))
    (protectedOptionLabels (numericCycleProfilePermutation unmarked)) none inventory

theorem numeric_pointed_coreach_option_vertex_model (pools : NumericCycleProfile)
    (vertices : FiniteListing V) (permutation : LabelIso V V)
    (unmarked : NumericCycleProfile) (same : PermutationOrbitInventory vertices permutation = unmarked.multiplicity)
    (inventory : Nat → Nat) :
    EquivariantCoReachPointedInventoryNumber (numericCycleProfileVertexListing pools)
      (numericCycleProfilePermutation pools) (optionListing vertices) (protectedOptionLabels permutation) none inventory =
        numericPointedCoReachTable pools unmarked inventory := by
  let labels := numericCycleProfileSourceLabels vertices permutation unmarked same
  exact equivariant_coreach_pointed_inventory_number_relabel (numericCycleProfileVertexListing pools)
    (numericCycleProfilePermutation pools) (optionListing vertices)
    (optionListing (numericCycleProfileVertexListing unmarked)) (protectedOptionLabels labels)
    (protectedOptionLabels permutation) (protectedOptionLabels (numericCycleProfilePermutation unmarked))
    (fun v => by
      cases v with
      | none => rfl
      | some v => exact congrArg some (numeric_cycle_profile_source_labels_commutes vertices permutation unmarked same v))
    none inventory

theorem numeric_pointed_coreach_table_model (pools : FiniteListing P) (pool : LabelIso P P)
    (poolProfile : NumericCycleProfile) (samePool : PermutationOrbitInventory pools pool = poolProfile.multiplicity)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (exit : V) (fixed : permutation.forward exit = exit)
    (unmarked : NumericCycleProfile)
    (same : PermutationOrbitInventory (subtypeListing vertices (fun v => v ≠ exit))
      (fixedRootComplementPermutation permutation exit fixed) = unmarked.multiplicity) (inventory : Nat → Nat) :
    EquivariantCoReachPointedInventoryNumber pools pool vertices permutation exit inventory =
      numericPointedCoReachTable poolProfile unmarked inventory := by
  have poolCount := equivariant_coreach_pointed_inventory_number_pool_relabel pools (numericCycleProfileVertexListing poolProfile)
    (numericCycleProfileSourceLabels pools pool poolProfile samePool) pool (numericCycleProfilePermutation poolProfile)
    (numeric_cycle_profile_source_labels_commutes pools pool poolProfile samePool) vertices permutation exit inventory
  have exitCount := equivariant_coreach_pointed_inventory_number_relabel (numericCycleProfileVertexListing poolProfile)
    (numericCycleProfilePermutation poolProfile) vertices (optionListing (subtypeListing vertices (fun v => v ≠ exit)))
    (sinkOptionLabels exit) permutation (protectedOptionLabels (fixedRootComplementPermutation permutation exit fixed))
    (sink_option_labels_commute permutation exit fixed) exit inventory
  rw [sink_option_labels_sink] at exitCount
  exact poolCount.trans (exitCount.trans (numeric_pointed_coreach_option_vertex_model poolProfile
    (subtypeListing vertices (fun v => v ≠ exit)) (fixedRootComplementPermutation permutation exit fixed) unmarked same inventory))

theorem numeric_pointed_coreach_full_profile_model (pools : FiniteListing P) (pool : LabelIso P P)
    (poolProfile : NumericCycleProfile) (samePool : PermutationOrbitInventory pools pool = poolProfile.multiplicity)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (exit : V) (fixed : permutation.forward exit = exit)
    (profile : NumericCycleProfile) (same : PermutationOrbitInventory vertices permutation = profile.multiplicity)
    (inventory : Nat → Nat) :
    EquivariantCoReachPointedInventoryNumber pools pool vertices permutation exit inventory =
      numericPointedCoReachTable poolProfile (numericCycleProfileRemoveUnit profile) inventory :=
  numeric_pointed_coreach_table_model pools pool poolProfile samePool vertices permutation exit fixed
    (numericCycleProfileRemoveUnit profile)
    (numeric_unit_cycle_removal_complement_profile vertices permutation profile same exit fixed) inventory

theorem actual_pointed_coreach_table_numeric (pools : FiniteListing P) (pool : LabelIso P P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (exit : V) (fixed : permutation.forward exit = exit)
    (inventory : Nat → Nat) :
    EquivariantCoReachPointedInventoryNumber pools pool vertices permutation exit inventory =
      numericPointedCoReachTable (actualPermutationNumericProfile pools pool)
        (numericCycleProfileRemoveUnit (actualPermutationNumericProfile vertices permutation)) inventory :=
  numeric_pointed_coreach_full_profile_model pools pool (actualPermutationNumericProfile pools pool) rfl
    vertices permutation exit fixed (actualPermutationNumericProfile vertices permutation) rfl inventory

end ReducibleFlow.Formal

