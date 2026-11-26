module
public import CyclicCentralizerDilation

@[expose] public section

/-! The entire numeric centralizer and vertex-weight dilation identities
are instantiated from actual cycle normalization, with no header guard. -/
namespace ReducibleFlow.Formal

theorem numeric_nonempty_profile_cycle (profile : NumericCycleProfile)
    (nonempty : numericCycleProfileCycleCount profile ≠ 0) : Nonempty (NumericCycleProfileIndex profile) := by
  let vertices := numericCycleProfileVertexListing profile
  let cycles := numericCycleProfileIndexListing profile
  have count := numeric_cycle_profile_atlas_cycle_count vertices cycles (numericCycleProfilePermutation profile)
    (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)
    (numericCycleProfileAtlas profile) profile (numeric_cycle_profile_index_inventory profile)
  cases listed : cycles.elements with
  | nil => exact False.elim (nonempty (count.trans (congrArg List.length listed)))
  | cons index _ => exact ⟨index⟩

theorem numeric_nonempty_profile_weight_positive (profile : NumericCycleProfile)
    (nonempty : numericCycleProfileCycleCount profile ≠ 0) : 0 < numericCycleProfileWeight profile := by
  obtain ⟨index⟩ := numeric_nonempty_profile_cycle profile nonempty
  have present := finite_listing_positive (numericCycleProfileVertexListing profile)
    (cyclicAtlasOrigin (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile) index)
  rw [numeric_cycle_profile_vertex_weight] at present
  exact present

theorem numeric_centralizer_quotient_dilation (profile : NumericCycleProfile) (length : Nat)
    (nonempty : numericCycleProfileCycleCount profile ≠ 0)
    (divisible : NumericCycleProfileDivisible profile (length + 1)) :
    numericCycleCentralizerFactor profile = (length + 1) ^ numericCycleProfileCycleCount profile *
      numericCycleCentralizerFactor (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length)) := by
  let vertices := numericCycleProfileVertexListing profile
  let cycles := numericCycleProfileIndexListing profile
  let sizes := numericCycleProfileIndexLength profile
  let positive := numeric_cycle_profile_index_positive profile
  let permutation := numericCycleProfilePermutation profile
  let atlas := numericCycleProfileAtlas profile
  have same := numeric_cycle_profile_index_inventory profile
  have divides := (numeric_cycle_profile_divisible_model cycles sizes profile same (length + 1)).mp divisible
  obtain ⟨witness⟩ := numeric_nonempty_profile_cycle profile nonempty
  let offsets := normalizedCycleOffsets cycles witness sizes length
  let newCycles := finListing (cycles.elements.length - 1 + 1)
  have original := actual_cycle_atlas_centralizer_factor vertices newCycles permutation
    (orbitCycleSizes length offsets) (orbit_cycle_sizes_positive length offsets)
    (normalizedCycleAtlas cycles witness permutation sizes positive atlas length divides) profile
    (numeric_cycle_profile_permutation_inventory profile)
  have quotientSame : PermutationOrbitInventory (returnCycleVertexListing offsets) (returnCyclePermutation offsets) =
      (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length)).multiplicity :=
    numeric_normalized_return_quotient_profile cycles witness sizes positive length divides profile same
  have returned := actual_cycle_atlas_centralizer_factor (returnCycleVertexListing offsets) newCycles
    (returnCyclePermutation offsets) (fun i => offsets i + 1) (fun i => Nat.zero_lt_succ (offsets i))
    (returnCycleAtlas offsets) (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length)) quotientSame
  have scaled := cycle_centralizer_factor_dilation newCycles (fun i => offsets i + 1) (length + 1) (Nat.zero_lt_succ length)
  have originalCount := numeric_cycle_profile_atlas_cycle_count vertices cycles permutation sizes positive atlas profile same
  have cycleNumber : newCycles.elements.length = numericCycleProfileCycleCount profile :=
    (fin_listing_length (cycles.elements.length - 1 + 1)).trans
      ((show cycles.elements.length - 1 + 1 = cycles.elements.length by
        have present := finite_listing_positive cycles witness; omega).trans originalCount.symm)
  rw [cycleNumber, ← returned] at scaled
  exact original.trans scaled

theorem numeric_profile_quotient_weight_dilation (profile : NumericCycleProfile) (length : Nat)
    (nonempty : numericCycleProfileCycleCount profile ≠ 0)
    (divisible : NumericCycleProfileDivisible profile (length + 1)) :
    numericCycleProfileWeight profile = (length + 1) *
      numericCycleProfileWeight (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length)) := by
  let vertices := numericCycleProfileVertexListing profile
  let cycles := numericCycleProfileIndexListing profile
  let sizes := numericCycleProfileIndexLength profile
  let positive := numeric_cycle_profile_index_positive profile
  let permutation := numericCycleProfilePermutation profile
  let atlas := numericCycleProfileAtlas profile
  have same := numeric_cycle_profile_index_inventory profile
  have divides := (numeric_cycle_profile_divisible_model cycles sizes profile same (length + 1)).mp divisible
  obtain ⟨witness⟩ := numeric_nonempty_profile_cycle profile nonempty
  have original := numeric_normalized_return_profile_original_weight vertices cycles witness permutation sizes positive atlas length divides
  have quotient := numeric_cycle_profile_weight_invariant (numericNormalizedReturnProfile cycles witness sizes length)
    (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length))
    (numeric_normalized_return_quotient_profile cycles witness sizes positive length divides profile same)
  exact (numeric_cycle_profile_vertex_weight profile).symm.trans
    (original.trans (congrArg (fun n => (length + 1) * n) quotient))

theorem numeric_profile_quotient_weight_positive (profile : NumericCycleProfile) (length : Nat)
    (nonempty : numericCycleProfileCycleCount profile ≠ 0)
    (divisible : NumericCycleProfileDivisible profile (length + 1)) :
    0 < numericCycleProfileWeight (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length)) := by
  have positive := numeric_nonempty_profile_weight_positive profile nonempty
  rw [numeric_profile_quotient_weight_dilation profile length nonempty divisible] at positive
  apply Nat.pos_of_ne_zero
  intro zero
  rw [zero, Nat.mul_zero] at positive
  exact Nat.not_lt_zero _ positive

end ReducibleFlow.Formal

