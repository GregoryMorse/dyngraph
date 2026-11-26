module
public import GgfCycleProfileColumns
public import LogCiSourceSteps

@[expose] public section

/-! Exact full cycle inventory of the literal sorted x*d key map.
All profile multiplicities are retained, including unsupported lengths. -/
namespace ReducibleFlow.Formal

def logCiDilatedWord (d : Nat) (word : List Nat) : List Nat :=
  sortedMassList (word.map (fun x => x * d))

theorem log_ci_dilated_word_count (word : List Nat) (d length : Nat) (positive : 0 < d) :
    (logCiDilatedWord d word).count length = if d ∣ length then word.count (length / d) else 0 := by
  unfold logCiDilatedWord
  rw [(sorted_mass_list_permutation _).count_eq]
  by_cases divides : d ∣ length
  · rw [ite_eq_left divides, List.count_eq_countP, List.countP_map, List.count_eq_countP]
    apply List.countP_congr
    intro x _
    simp only [Function.comp_def, beq_iff_eq]
    constructor
    · intro same
      rw [← same, Nat.mul_div_cancel x positive]
    · intro same
      rw [same]
      exact Nat.div_mul_cancel divides
  · rw [ite_eq_right divides, List.count_eq_countP, List.countP_map]
    have empty : ∀ x, x ∈ word → ¬(x * d == length) := by
      intro x _ same
      have equal := beq_iff_eq.mp same
      exact divides (equal ▸ Nat.dvd_mul_left d x)
    exact List.countP_eq_zero.mpr empty

def logCiDilatedProfile (profile : NumericCycleProfile) (d : Nat) (_positive : 0 < d) : NumericCycleProfile where
  bound := d * profile.bound
  multiplicity := fun length => if d ∣ length then profile.multiplicity (length / d) else 0
  zero := by simp only [Nat.dvd_zero, ite_true, Nat.zero_div, profile.zero]
  outside length beyond := by
    by_cases divides : d ∣ length
    · rw [ite_eq_left divides]
      apply profile.outside
      have full := Nat.div_mul_cancel divides
      by_cases inside : length / d ≤ profile.bound
      · have bounded := Nat.mul_le_mul_right d inside
        rw [full, Nat.mul_comm profile.bound d] at bounded
        omega
      · omega
    · rw [ite_eq_right divides]

theorem log_ci_dilated_profile_column (profile : NumericCycleProfile) (d : Nat) (positive : 0 < d) :
    logCiDilatedWord d (unrestrictedCycleProfileWord profile) =
      unrestrictedCycleProfileWord (logCiDilatedProfile profile d positive) := by
  have same : (logCiDilatedWord d (unrestrictedCycleProfileWord profile)).Perm
      (unrestrictedCycleProfileWord (logCiDilatedProfile profile d positive)) := by
    apply List.perm_iff_count.mpr
    intro length
    rw [log_ci_dilated_word_count _ d length positive,
      unrestricted_profile_word_multiplicity, unrestricted_profile_word_multiplicity]
    rfl
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ forward backward => Nat.le_antisymm forward backward)
    (sorted_mass_list_ordered _) (ggf_profile_word_ordered _) same

theorem log_ci_profile_divisible_all_lengths (profile : NumericCycleProfile) (d : Nat) :
    NumericCycleProfileDivisible profile d ↔ ∀ length, 0 < profile.multiplicity length → d ∣ length := by
  constructor
  · intro divides length occupied
    have bounded : length < profile.bound + 1 := by
      by_cases beyond : profile.bound < length
      · have empty := profile.outside length beyond
        omega
      · omega
    exact divides ⟨length, bounded⟩ occupied
  · intro divides length occupied
    exact divides length.val occupied

theorem log_ci_dilated_profile_quotient_inventory (profile : NumericCycleProfile) (d : Nat) (positive : 0 < d) :
    (numericCycleProfileQuotient (logCiDilatedProfile profile d positive) d positive).multiplicity = profile.multiplicity := by
  funext length
  change (if d ∣ d * length then profile.multiplicity (d * length / d) else 0) = _
  rw [ite_eq_left (Nat.dvd_mul_right d length), Nat.mul_div_cancel_left length positive]

theorem log_ci_divisible_profile_restore_inventory (profile : NumericCycleProfile) (d : Nat) (positive : 0 < d)
    (divides : NumericCycleProfileDivisible profile d) :
    (logCiDilatedProfile (numericCycleProfileQuotient profile d positive) d positive).multiplicity = profile.multiplicity := by
  funext length
  change (if d ∣ length then profile.multiplicity (d * (length / d)) else 0) = _
  by_cases present : d ∣ length
  · rw [ite_eq_left present, Nat.mul_div_cancel' present]
  · rw [ite_eq_right present]
    by_cases occupied : 0 < profile.multiplicity length
    · exact False.elim (present ((log_ci_profile_divisible_all_lengths profile d).mp divides length occupied))
    · omega

theorem log_ci_source_profile_column_iff (input output : NumericCycleProfile) (d : Nat) (positive : 0 < d) :
    logCiDilatedWord d (unrestrictedCycleProfileWord input) = unrestrictedCycleProfileWord output ↔
      NumericCycleProfileDivisible output d ∧
        (numericCycleProfileQuotient output d positive).multiplicity = input.multiplicity := by
  rw [log_ci_dilated_profile_column input d positive]
  constructor
  · intro same
    have inventory : (logCiDilatedProfile input d positive).multiplicity = output.multiplicity := by
      funext length
      exact (unrestricted_profile_word_multiplicity _ length).symm.trans
        ((congrArg (fun word => word.count length) same).trans (unrestricted_profile_word_multiplicity _ length))
    have divides : NumericCycleProfileDivisible output d := by
      apply (log_ci_profile_divisible_all_lengths output d).mpr
      intro length occupied
      rw [← congrFun inventory length] at occupied
      change 0 < (if d ∣ length then input.multiplicity (length / d) else 0) at occupied
      by_cases present : d ∣ length
      · exact present
      · rw [ite_eq_right present] at occupied; omega
    refine ⟨divides, ?_⟩
    funext length
    change output.multiplicity (d * length) = input.multiplicity length
    rw [← congrFun inventory (d * length)]
    exact congrFun (log_ci_dilated_profile_quotient_inventory input d positive) length
  · intro matching
    apply ggf_profile_word_inventory_equal
    funext length
    change (if d ∣ length then input.multiplicity (length / d) else 0) = _
    rw [← congrFun matching.2 (length / d)]
    exact congrFun (log_ci_divisible_profile_restore_inventory output d positive matching.1) length

end ReducibleFlow.Formal

