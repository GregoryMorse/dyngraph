module
public import StrongSingleOrbitCounts
public import NumericQuotientCycleProfiles
public import NumericUniformSingleOrbitContent

@[expose] public section

/-! Complete numeric single-orbit Strong cell, including empty/nondivisible
zeros. Unpointed atoms have NO fixed-header or multiplicity(d) guard. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

theorem actual_strong_profile_count_invariant (loops : Bool) (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) : actualStrongProfileCount loops first = actualStrongProfileCount loops second :=
  strong_invariant_count_same_inventory (numericCycleProfileVertexListing first) (numericCycleProfileVertexListing second)
    (numericCycleProfilePermutation first) (numericCycleProfilePermutation second)
    ((numeric_cycle_profile_permutation_inventory first).trans
      (same.trans (numeric_cycle_profile_permutation_inventory second).symm)) loops

theorem exact_strong_single_orbit_profile_formula (vertices : FiniteListing V) (cycles : FiniteListing I)
    (witness : I) (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas permutation sizes positive) (length : Nat)
    (divides : ∀ index, length + 1 ∣ sizes index) (profile : NumericCycleProfile)
    (same : CycleIndexLengthInventory cycles sizes = profile.multiplicity) (anchor : V) (loops : Bool) :
    exactStrongSingleOrbitNumber vertices permutation length anchor loops =
      (length + 1) ^ (cycles.elements.length - 1) *
        actualStrongProfileCount loops (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length)) := by
  have actual := exact_strong_single_orbit_general_cycle_formula vertices cycles witness permutation sizes positive atlas
    length divides anchor loops
  have model := actual_strong_profile_count_model
    (returnCycleVertexListing (normalizedCycleOffsets cycles witness sizes length))
    (returnCyclePermutation (normalizedCycleOffsets cycles witness sizes length)) loops
    (numericNormalizedReturnProfile cycles witness sizes length) rfl
  have quotient := actual_strong_profile_count_invariant loops
    (numericNormalizedReturnProfile cycles witness sizes length)
    (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length))
    (numeric_normalized_return_quotient_profile cycles witness sizes positive length divides profile same)
  exact actual.trans (congrArg (fun count => (length + 1) ^ (cycles.elements.length - 1) * count) (model.trans quotient))

theorem exact_strong_single_orbit_zero_of_nondvd (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor vertex : V) (n : Nat)
    (returns : (permutation.power n).forward vertex = vertex) (missing : ¬ length + 1 ∣ n) (loops : Bool) :
    exactStrongSingleOrbitNumber vertices permutation length anchor loops = 0 := by
  apply cardinality_empty ⟨exactStrongSingleOrbitPopulationListing vertices permutation length anchor loops⟩
  intro population
  exact missing (partition_block_period_divides_occupied_return population.fst.val anchor vertex (length + 1) n
    population.fst.property.2 (population.fst.property.1 (Quotient.mk population.fst.val.val vertex)) returns)

noncomputable def numericStrongSingleOrbitContent (loops : Bool) (profile : NumericCycleProfile) (length : Nat) : Nat := by
  classical
  exact if numericCycleProfileCycleCount profile = 0 then 0 else
    if NumericCycleProfileDivisible profile (length + 1) then
      (length + 1) ^ (numericCycleProfileCycleCount profile - 1) *
        actualStrongProfileCount loops (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length))
    else 0

theorem numeric_strong_single_orbit_content_model (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas permutation sizes positive) (profile : NumericCycleProfile)
    (same : CycleIndexLengthInventory cycles sizes = profile.multiplicity) (length : Nat) (anchor : V) (loops : Bool) :
    exactStrongSingleOrbitNumber vertices permutation length anchor loops = numericStrongSingleOrbitContent loops profile length := by
  classical
  have cycleCount := numeric_cycle_profile_atlas_cycle_count vertices cycles permutation sizes positive atlas profile same
  have present : numericCycleProfileCycleCount profile ≠ 0 := by
    rw [cycleCount]
    exact Nat.ne_of_gt (finite_listing_positive cycles (atlas.labels.forward anchor).fst)
  unfold numericStrongSingleOrbitContent
  rw [ite_eq_right present]
  by_cases divisible : NumericCycleProfileDivisible profile (length + 1)
  · rw [ite_eq_left divisible, cycleCount]
    exact exact_strong_single_orbit_profile_formula vertices cycles (atlas.labels.forward anchor).fst
      permutation sizes positive atlas length
      ((numeric_cycle_profile_divisible_model cycles sizes profile same (length + 1)).mp divisible) profile same anchor loops
  · rw [ite_eq_right divisible]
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
    exact exact_strong_single_orbit_zero_of_nondvd vertices permutation length anchor vertex (sizes index) returns missing loops

theorem numeric_strong_single_orbit_literal_graph_count (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas permutation sizes positive) (profile : NumericCycleProfile)
    (same : CycleIndexLengthInventory cycles sizes = profile.multiplicity) (length : Nat) (anchor : V) (loops : Bool) :
    finiteCardinality ⟨exactStrongSingleOrbitGraphListing vertices permutation length anchor loops⟩ =
      numericStrongSingleOrbitContent loops profile length :=
  (exact_strong_single_orbit_literal_graph_count vertices permutation length anchor loops).trans
    (numeric_strong_single_orbit_content_model vertices cycles permutation sizes positive atlas profile same length anchor loops)

theorem numeric_strong_single_orbit_empty (loops : Bool) (profile : NumericCycleProfile) (length : Nat)
    (empty : numericCycleProfileCycleCount profile = 0) : numericStrongSingleOrbitContent loops profile length = 0 := by
  classical
  unfold numericStrongSingleOrbitContent
  rw [ite_eq_left empty]

theorem numeric_strong_single_orbit_no_header_guard (loops : Bool) (profile : NumericCycleProfile) (length : Nat)
    (nonempty : numericCycleProfileCycleCount profile ≠ 0)
    (divisible : NumericCycleProfileDivisible profile (length + 1)) :
    numericStrongSingleOrbitContent loops profile length =
      (length + 1) ^ (numericCycleProfileCycleCount profile - 1) *
        actualStrongProfileCount loops (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length)) := by
  classical
  unfold numericStrongSingleOrbitContent
  rw [ite_eq_right nonempty, ite_eq_left divisible]

end ReducibleFlow.Formal

