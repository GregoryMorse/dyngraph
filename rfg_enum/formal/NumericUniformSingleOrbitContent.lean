module
public import CycleInventoryDivisibility

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

noncomputable def numericUniformSingleOrbitContent (profile : NumericCycleProfile) (length : Nat) : Nat := by
  classical
  exact if NumericCycleProfileDivisible profile (length + 1) then
    (length + 1) ^ (numericCycleProfileCycleCount profile - 1) *
      (profile.multiplicity (length + 1) *
        numericFixedHeaderTable (numericCycleProfileRemoveUnit
          (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length))))
  else 0

theorem numeric_uniform_single_orbit_content_model (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas permutation sizes positive) (profile : NumericCycleProfile)
    (same : CycleIndexLengthInventory cycles sizes = profile.multiplicity) (length : Nat) (anchor : V) :
    ExactSingleOrbitDecoratedNumber vertices permutation length anchor = numericUniformSingleOrbitContent profile length := by
  classical
  unfold numericUniformSingleOrbitContent
  by_cases divisible : NumericCycleProfileDivisible profile (length + 1)
  · rw [if_pos divisible]
    exact numeric_single_orbit_profile_content_formula vertices cycles (atlas.labels.forward anchor).fst
      permutation sizes positive atlas length
      ((numeric_cycle_profile_divisible_model cycles sizes profile same (length + 1)).mp divisible) profile same anchor
  · rw [if_neg divisible]
    have incompatible : ∃ index, ¬ length + 1 ∣ sizes index := by
      by_cases found : ∃ index, ¬ length + 1 ∣ sizes index
      · exact found
      · apply False.elim
        apply divisible
        apply (numeric_cycle_profile_divisible_model cycles sizes profile same (length + 1)).mpr
        intro index
        by_cases fits : length + 1 ∣ sizes index
        · exact fits
        · exact False.elim (found ⟨index, fits⟩)
    obtain ⟨index, missing⟩ := incompatible
    let vertex := atlas.labels.backward (cyclicAtlasOrigin sizes positive index)
    have returns := (cycle_atlas_exact_period atlas vertex).2.1
    change (permutation.power
      (sizes (atlas.labels.forward (atlas.labels.backward (cyclicAtlasOrigin sizes positive index))).fst)).forward vertex = vertex at returns
    rw [atlas.labels.right_inverse] at returns
    exact exact_single_orbit_number_zero_of_nondvd vertices permutation length anchor vertex (sizes index) returns missing

theorem numeric_uniform_single_orbit_content_zero_without_period (profile : NumericCycleProfile) (length : Nat)
    (missing : profile.multiplicity (length + 1) = 0) : numericUniformSingleOrbitContent profile length = 0 := by
  classical
  unfold numericUniformSingleOrbitContent
  split <;> simp [missing]

theorem numeric_uniform_single_orbit_nonzero_divisible (profile : NumericCycleProfile) (length : Nat)
    (nonzero : numericUniformSingleOrbitContent profile length ≠ 0) :
    NumericCycleProfileDivisible profile (length + 1) := by
  classical
  by_cases divisible : NumericCycleProfileDivisible profile (length + 1)
  · exact divisible
  · unfold numericUniformSingleOrbitContent at nonzero
    rw [if_neg divisible] at nonzero
    exact False.elim (nonzero rfl)

theorem numeric_uniform_single_orbit_recursive_state_decreases (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas permutation sizes positive) (profile : NumericCycleProfile)
    (same : CycleIndexLengthInventory cycles sizes = profile.multiplicity) (length : Nat)
    (nonzero : numericUniformSingleOrbitContent profile length ≠ 0) :
    numericCycleProfileWeight (numericCycleProfileRemoveUnit
        (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length))) < numericCycleProfileWeight profile := by
  have divisible := numeric_uniform_single_orbit_nonzero_divisible profile length nonzero
  have present : 0 < profile.multiplicity (length + 1) := by
    by_cases missing : profile.multiplicity (length + 1) = 0
    · exact False.elim (nonzero (numeric_uniform_single_orbit_content_zero_without_period profile length missing))
    · omega
  exact numeric_quotient_unit_removal_decreases vertices cycles (Classical.choose
    ((cycle_length_inventory_positive_iff cycles sizes (length + 1)).mp
      (show 0 < CycleIndexLengthInventory cycles sizes (length + 1) by rw [congrFun same (length + 1)]; exact present)))
    permutation sizes positive atlas length
    ((numeric_cycle_profile_divisible_model cycles sizes profile same (length + 1)).mp divisible) profile same present

def singleOrbitContentCell (fixedHeaderValue : NumericCycleProfile → Nat)
    (profile : NumericCycleProfile) (length : Nat) : Nat :=
  let _ : Decidable (NumericCycleProfileDivisible profile (length + 1)) :=
    inferInstanceAs (Decidable (∀ index : Fin (profile.bound + 1),
      0 < profile.multiplicity index.val → length + 1 ∣ index.val))
  if profile.multiplicity (length + 1) = 0 then 0 else
    if NumericCycleProfileDivisible profile (length + 1) then
      (length + 1) ^ (numericCycleProfileCycleCount profile - 1) *
        (profile.multiplicity (length + 1) *
          fixedHeaderValue (numericCycleProfileRemoveUnit
            (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length))))
    else 0

theorem numeric_uniform_single_orbit_content_cell (profile : NumericCycleProfile) (length : Nat) :
    numericUniformSingleOrbitContent profile length = singleOrbitContentCell numericFixedHeaderTable profile length := by
  classical
  unfold numericUniformSingleOrbitContent singleOrbitContentCell
  by_cases missing : profile.multiplicity (length + 1) = 0 <;>
    by_cases divisible : NumericCycleProfileDivisible profile (length + 1) <;> simp [missing, divisible]

end ReducibleFlow.Formal

