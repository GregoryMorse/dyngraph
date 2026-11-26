module
public import StandaloneUnlabeledCfgProfileSelections
public import NumericTableEvaluatorModels

@[expose] public section

/-! Literal positive tuple decoding and the full source gamma quotient.
Every cycle occurrence, including repetitions, is retained by division.
The profile adapter preserves multiplicities and original vertex weight. -/
namespace ReducibleFlow.Formal

def standaloneUnlabeledWordProfile (word : List Nat)
    (positive : ∀ length, length ∈ word → 0 < length) : NumericCycleProfile where
  bound := word.sum
  multiplicity := word.count
  zero := List.count_eq_zero_of_not_mem (fun present => Nat.lt_irrefl 0 (positive 0 present))
  outside _length beyond := List.count_eq_zero_of_not_mem
    (fun present => Nat.not_le_of_gt beyond (nat_member_le_list_sum present))

theorem standalone_unlabeled_word_profile_inventory (word : List Nat)
    (positive : ∀ length, length ∈ word → 0 < length) :
    (standaloneUnlabeledWordProfile word positive).multiplicity = word.count := rfl

theorem standalone_unlabeled_word_profile_mass (word : List Nat)
    (positive : ∀ length, length ∈ word → 0 < length) :
    numericCycleProfileWeight (standaloneUnlabeledWordProfile word positive) = word.sum :=
  python_partition_word_count_weight word.sum word
    (fun _ member => nat_member_le_list_sum member)

theorem standalone_unlabeled_word_profile_sorted (word : List Nat)
    (positive : ∀ length, length ∈ word → 0 < length) :
    unrestrictedCycleProfileWord (standaloneUnlabeledWordProfile word positive) = sortedMassList word := by
  have same : (unrestrictedCycleProfileWord (standaloneUnlabeledWordProfile word positive)).Perm
      (sortedMassList word) := by
    apply List.perm_iff_count.mpr
    intro length
    exact (unrestricted_profile_word_multiplicity _ length).trans
      ((sorted_mass_list_permutation word).count_eq length).symm
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ first second => Nat.le_antisymm first second)
    (ggf_profile_word_ordered _) (sorted_mass_list_ordered word) same

def standaloneUnlabeledQuotientWord (period : Nat) (word : List Nat) : List Nat :=
  sortedMassList (word.map (fun length => length / period))

def standaloneUnlabeledGamma (period largest : Nat) (selected : List Nat) : List Nat :=
  sortedMassList (largest / period :: selected.map (fun length => length / period))

theorem standalone_unlabeled_gamma_literal (period largest : Nat) (selected : List Nat) :
    standaloneUnlabeledGamma period largest selected =
      standaloneUnlabeledQuotientWord period (largest :: selected) := rfl

theorem standalone_unlabeled_divided_word_count (period : Nat) (positive : 0 < period)
    (word : List Nat) (divides : ∀ length, length ∈ word → period ∣ length) (target : Nat) :
    (word.map (fun length => length / period)).count target = word.count (period * target) := by
  induction word with
  | nil => rfl
  | cons head word ih =>
    have product : period * (head / period) = head :=
      (Nat.mul_comm period (head / period)).trans (Nat.div_mul_cancel (divides head List.mem_cons_self))
    have matching : head / period = target ↔ head = period * target :=
      ⟨fun same => product.symm.trans (congrArg (period * ·) same),
        fun same => Nat.eq_of_mul_eq_mul_left positive (product.trans same)⟩
    have tail := ih (fun length member => divides length (List.mem_cons_of_mem head member))
    by_cases same : head / period = target
    · rw [List.map_cons, same, List.count_cons_self, matching.mp same,
        List.count_cons_self, tail]
    · simp only [List.map_cons, List.count_cons_of_ne same,
        List.count_cons_of_ne (fun equal => same (matching.mpr equal)), tail]

theorem standalone_unlabeled_profile_word_divisible (profile : NumericCycleProfile)
    (period : Nat) (divisible : NumericCycleProfileDivisible profile period) :
    ∀ length, length ∈ unrestrictedCycleProfileWord profile → period ∣ length := by
  intro length member
  have occupied := List.count_pos_iff.mpr member
  rw [unrestricted_profile_word_multiplicity] at occupied
  have bound : length ≤ profile.bound := by
    by_cases within : length ≤ profile.bound
    · exact within
    · have none := profile.outside length (by omega)
      omega
  exact divisible ⟨length, Nat.lt_succ_of_le bound⟩ occupied

theorem standalone_unlabeled_quotient_word_native (profile : NumericCycleProfile)
    (period : Nat) (positive : 0 < period) (divisible : NumericCycleProfileDivisible profile period) :
    standaloneUnlabeledQuotientWord period (unrestrictedCycleProfileWord profile) =
      unrestrictedCycleProfileWord (numericCycleProfileQuotient profile period positive) := by
  have same : (standaloneUnlabeledQuotientWord period (unrestrictedCycleProfileWord profile)).Perm
      (unrestrictedCycleProfileWord (numericCycleProfileQuotient profile period positive)) := by
    apply List.perm_iff_count.mpr
    intro length
    unfold standaloneUnlabeledQuotientWord
    rw [(sorted_mass_list_permutation _).count_eq,
      standalone_unlabeled_divided_word_count period positive _
        (standalone_unlabeled_profile_word_divisible profile period divisible),
      unrestricted_profile_word_multiplicity, unrestricted_profile_word_multiplicity]
    rfl
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ first second => Nat.le_antisymm first second)
    (sorted_mass_list_ordered _) (ggf_profile_word_ordered _) same

theorem standalone_unlabeled_quotient_word_length (period : Nat) (word : List Nat) :
    (standaloneUnlabeledQuotientWord period word).length = word.length := by
  rw [standaloneUnlabeledQuotientWord, sorted_mass_list_length, List.length_map]

theorem standalone_unlabeled_profile_word_cycle_count (profile : NumericCycleProfile) :
    (unrestrictedCycleProfileWord profile).length = numericCycleProfileCycleCount profile := by
  rw [unrestricted_profile_word_listing, List.length_map]
  exact (numeric_cycle_profile_atlas_cycle_count (numericCycleProfileVertexListing profile)
    (numericCycleProfileIndexListing profile) (numericCycleProfilePermutation profile)
    (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)
    (numericCycleProfileAtlas profile) profile (numeric_cycle_profile_index_inventory profile)).symm

theorem standalone_unlabeled_quotient_word_unit_count (profile : NumericCycleProfile)
    (period : Nat) (positive : 0 < period) (divisible : NumericCycleProfileDivisible profile period) :
    (standaloneUnlabeledQuotientWord period (unrestrictedCycleProfileWord profile)).count 1 =
      profile.multiplicity period := by
  rw [standalone_unlabeled_quotient_word_native profile period positive divisible,
    unrestricted_profile_word_multiplicity]
  exact congrArg profile.multiplicity (Nat.mul_one period)

theorem standalone_unlabeled_remove_unit_native_word (profile : NumericCycleProfile) :
    standaloneUnlabeledMsSub (unrestrictedCycleProfileWord profile) [1] =
      unrestrictedCycleProfileWord (numericCycleProfileRemoveUnit profile) := by
  have same : (standaloneUnlabeledMsSub (unrestrictedCycleProfileWord profile) [1]).Perm
      (unrestrictedCycleProfileWord (numericCycleProfileRemoveUnit profile)) := by
    apply List.perm_iff_count.mpr
    intro length
    rw [standalone_unlabeled_ms_sub_count, unrestricted_profile_word_multiplicity,
      unrestricted_profile_word_multiplicity]
    by_cases unit : length = 1
    · subst length; simp [numericCycleProfileRemoveUnit, removeOrbitInventory]
    · simp [numericCycleProfileRemoveUnit, removeOrbitInventory, Ne.symm unit]
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ first second => Nat.le_antisymm first second)
    (sorted_mass_list_ordered _) (ggf_profile_word_ordered _) same

end ReducibleFlow.Formal

