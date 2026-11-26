module
public import NumericUniformSingleOrbitContent

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem numeric_single_orbit_call_decreases (profile : NumericCycleProfile) (length : Nat)
    (divisible : NumericCycleProfileDivisible profile (length + 1))
    (present : 0 < profile.multiplicity (length + 1)) :
    numericCycleProfileWeight (numericCycleProfileRemoveUnit
        (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length))) <
      numericCycleProfileWeight profile := by
  classical
  have same := numeric_cycle_profile_index_inventory profile
  have occupied : 0 < CycleIndexLengthInventory (numericCycleProfileIndexListing profile)
      (numericCycleProfileIndexLength profile) (length + 1) := by
    rw [congrFun same (length + 1)]
    exact present
  obtain ⟨witness, _⟩ := (cycle_length_inventory_positive_iff
    (numericCycleProfileIndexListing profile) (numericCycleProfileIndexLength profile) (length + 1)).mp occupied
  exact numeric_quotient_unit_removal_decreases (numericCycleProfileVertexListing profile)
    (numericCycleProfileIndexListing profile) witness (numericCycleProfilePermutation profile)
    (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)
    (numericCycleProfileAtlas profile) length
    ((numeric_cycle_profile_divisible_model (numericCycleProfileIndexListing profile)
      (numericCycleProfileIndexLength profile) profile same (length + 1)).mp divisible) profile same present

theorem single_orbit_content_cell_zero_without_period (fixedHeaderValue : NumericCycleProfile → Nat)
    (profile : NumericCycleProfile) (length : Nat) (missing : profile.multiplicity (length + 1) = 0) :
    singleOrbitContentCell fixedHeaderValue profile length = 0 := by
  unfold singleOrbitContentCell
  simp [missing]

/-- Every lookup performed by the guarded cell is at a strictly smaller
numeric state. This is a dependency statement, not a graph enumerator. -/
theorem single_orbit_content_cell_smaller_lookup (profile : NumericCycleProfile) (length : Nat)
    (first second : NumericCycleProfile → Nat)
    (same : ∀ child, numericCycleProfileWeight child < numericCycleProfileWeight profile →
      first child = second child) :
    singleOrbitContentCell first profile length = singleOrbitContentCell second profile length := by
  classical
  unfold singleOrbitContentCell
  by_cases missing : profile.multiplicity (length + 1) = 0
  · simp [missing]
  · by_cases divisible : NumericCycleProfileDivisible profile (length + 1)
    · have present : 0 < profile.multiplicity (length + 1) := by omega
      have child := same (numericCycleProfileRemoveUnit
        (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length)))
        (numeric_single_orbit_call_decreases profile length divisible present)
      simp [missing, divisible, child]
    · simp [missing, divisible]

end ReducibleFlow.Formal

