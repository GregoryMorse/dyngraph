module
public import CyclicAtlasFixedPoints

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def numericPointedRegionTable (profile : NumericCycleProfile) : Nat :=
  profile.multiplicity 1 * numericFixedHeaderTable (numericCycleProfileRemoveUnit profile)

theorem numeric_pointed_region_table_model (vertices : FiniteListing V)
    (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    finiteCardinality ⟨pointedEquivariantRegionListing vertices permutation⟩ = numericPointedRegionTable profile := by
  classical
  have fixedCount := (permutation_fixed_point_inventory vertices permutation).trans (congrFun same 1)
  by_cases existsFixed : ∃ header, permutation.forward header = header
  · obtain ⟨header, fixed⟩ := existsFixed
    exact (numeric_unit_cycle_removal_pointed_model vertices permutation profile same header fixed).trans
      (congrArg (fun count => count * numericFixedHeaderTable (numericCycleProfileRemoveUnit profile)) fixedCount)
  · have noFixed : ∀ header, permutation.forward header ≠ header :=
      fun header fixed => existsFixed ⟨header, fixed⟩
    have empty := finite_listing_empty (permutationFixedPointListing vertices permutation)
      (fun header => noFixed header.val header.property)
    have zero : profile.multiplicity 1 = 0 :=
      fixedCount.symm.trans (congrArg List.length empty)
    unfold numericPointedRegionTable
    rw [pointed_equivariant_region_no_fixed_points vertices permutation noFixed, zero, Nat.zero_mul]

theorem numeric_pointed_region_table_realization (profile : NumericCycleProfile) :
    finiteCardinality ⟨pointedEquivariantRegionListing (numericCycleProfileVertexListing profile)
        (numericCycleProfilePermutation profile)⟩ = numericPointedRegionTable profile :=
  numeric_pointed_region_table_model _ _ profile (numeric_cycle_profile_permutation_inventory profile)

theorem numeric_unit_cycle_fixed_vertex (profile : NumericCycleProfile)
    (present : 0 < profile.multiplicity 1) :
    ∃ header, (numericCycleProfilePermutation profile).forward header = header := by
  classical
  by_cases existsFixed : ∃ header, (numericCycleProfilePermutation profile).forward header = header
  · exact existsFixed
  · have empty := finite_listing_empty
      (permutationFixedPointListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile))
      (fun header => existsFixed ⟨header.val, header.property⟩)
    have fixedCount := (permutation_fixed_point_inventory (numericCycleProfileVertexListing profile)
      (numericCycleProfilePermutation profile)).trans (congrFun (numeric_cycle_profile_permutation_inventory profile) 1)
    have zero : profile.multiplicity 1 = 0 := fixedCount.symm.trans (congrArg List.length empty)
    omega

theorem numeric_unit_cycle_removal_weight (profile : NumericCycleProfile)
    (present : 0 < profile.multiplicity 1) :
    numericCycleProfileWeight (numericCycleProfileRemoveUnit profile) = numericCycleProfileWeight profile - 1 := by
  obtain ⟨header, fixed⟩ := numeric_unit_cycle_fixed_vertex profile present
  exact numeric_unit_cycle_removal_weight_model _ _ profile
    (numeric_cycle_profile_permutation_inventory profile) header fixed

theorem numeric_unit_cycle_removal_strict (profile : NumericCycleProfile)
    (present : 0 < profile.multiplicity 1) :
    numericCycleProfileWeight (numericCycleProfileRemoveUnit profile) < numericCycleProfileWeight profile := by
  obtain ⟨header, fixed⟩ := numeric_unit_cycle_fixed_vertex profile present
  exact numeric_unit_cycle_removal_strict_model _ _ profile
    (numeric_cycle_profile_permutation_inventory profile) header fixed

end ReducibleFlow.Formal


