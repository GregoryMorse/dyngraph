module
public import FixedUnitCycleRemoval

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def numericCycleProfileRemoveUnit (profile : NumericCycleProfile) : NumericCycleProfile where
  bound := profile.bound
  multiplicity := removeOrbitInventory profile.multiplicity 1
  zero := by simp [removeOrbitInventory, profile.zero]
  outside length above := by
    have zero := profile.outside length above
    simp [removeOrbitInventory, zero]

theorem numeric_unit_cycle_removal_complement_profile (vertices : FiniteListing V)
    (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation = profile.multiplicity)
    (header : V) (fixed : permutation.forward header = header) :
    PermutationOrbitInventory (subtypeListing vertices (fun vertex => vertex ≠ header))
        (fixedRootComplementPermutation permutation header fixed) =
      (numericCycleProfileRemoveUnit profile).multiplicity :=
  (permutation_fixed_header_complement_inventory vertices permutation header fixed).trans
    (congrArg (fun inventory => removeOrbitInventory inventory 1) same)

theorem numeric_unit_cycle_removal_region_model (vertices : FiniteListing V)
    (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation = profile.multiplicity)
    (header : V) (fixed : permutation.forward header = header) :
    finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation header⟩ =
      numericFixedHeaderTable (numericCycleProfileRemoveUnit profile) :=
  (equivariant_region_fixed_header_split vertices permutation header fixed).trans
    (numeric_fixed_header_table_model _ _ (numericCycleProfileRemoveUnit profile)
      (numeric_unit_cycle_removal_complement_profile vertices permutation profile same header fixed))

theorem numeric_unit_cycle_removal_weight_model (vertices : FiniteListing V)
    (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation = profile.multiplicity)
    (header : V) (fixed : permutation.forward header = header) :
    numericCycleProfileWeight (numericCycleProfileRemoveUnit profile) = numericCycleProfileWeight profile - 1 := by
  have fullWeight := (numeric_cycle_profile_weight_invariant
    (actualPermutationNumericProfile vertices permutation) profile same).symm.trans
      (actual_permutation_numeric_profile_weight vertices permutation)
  have remainingWeight := (numeric_cycle_profile_weight_invariant
    (actualPermutationNumericProfile (subtypeListing vertices (fun vertex => vertex ≠ header))
      (fixedRootComplementPermutation permutation header fixed)) (numericCycleProfileRemoveUnit profile)
    (numeric_unit_cycle_removal_complement_profile vertices permutation profile same header fixed)).symm.trans
      (actual_permutation_numeric_profile_weight (subtypeListing vertices (fun vertex => vertex ≠ header))
        (fixedRootComplementPermutation permutation header fixed))
  exact remainingWeight.trans ((allowed_one_length vertices header).trans
    (congrArg (fun size => size - 1) fullWeight.symm))

theorem numeric_unit_cycle_removal_strict_model (vertices : FiniteListing V)
    (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation = profile.multiplicity)
    (header : V) (fixed : permutation.forward header = header) :
    numericCycleProfileWeight (numericCycleProfileRemoveUnit profile) < numericCycleProfileWeight profile := by
  have fullWeight := (numeric_cycle_profile_weight_invariant
    (actualPermutationNumericProfile vertices permutation) profile same).symm.trans
      (actual_permutation_numeric_profile_weight vertices permutation)
  have positive := finite_listing_positive vertices header
  rw [numeric_unit_cycle_removal_weight_model vertices permutation profile same header fixed]
  omega

theorem numeric_unit_cycle_removal_pointed_model (vertices : FiniteListing V)
    (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation = profile.multiplicity)
    (header : V) (fixed : permutation.forward header = header) :
    finiteCardinality ⟨pointedEquivariantRegionListing vertices permutation⟩ =
      (permutationFixedPointListing vertices permutation).elements.length *
        numericFixedHeaderTable (numericCycleProfileRemoveUnit profile) :=
  (pointed_equivariant_region_count vertices permutation fixed).trans
    (congrArg (fun number => (permutationFixedPointListing vertices permutation).elements.length * number)
      (numeric_unit_cycle_removal_region_model vertices permutation profile same header fixed))

end ReducibleFlow.Formal


