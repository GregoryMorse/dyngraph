module
public import LogCiCycleProfileDilation

@[expose] public section

/-! Exact quotient/dilation profiles and their literal complete typed
partition coordinates; rebasing loses no cycle lengths or multiplicities. -/
namespace ReducibleFlow.Formal

theorem log_ci_dilated_profile_weight (profile : NumericCycleProfile) (d : Nat) (positive : 0 < d) :
    numericCycleProfileWeight (logCiDilatedProfile profile d positive) = d * numericCycleProfileWeight profile := by
  rw [← unrestricted_profile_word_weight (logCiDilatedProfile profile d positive),
    ← log_ci_dilated_profile_column profile d positive]
  change (sortedMassList ((unrestrictedCycleProfileWord profile).map (fun x => x * d))).sum = _
  rw [sorted_mass_list_total]
  calc
    ((unrestrictedCycleProfileWord profile).map (fun x => x * d)).sum =
        ((unrestrictedCycleProfileWord profile).map (fun x => d * x)).sum :=
      congrArg List.sum (List.map_congr_left (fun x _ => Nat.mul_comm x d))
    _ = d * ((unrestrictedCycleProfileWord profile).map (fun x => x)).sum := sum_map_mul_left _ (fun x => x) d
    _ = d * numericCycleProfileWeight profile := by
      rw [List.map_id_fun']
      change d * (unrestrictedCycleProfileWord profile).sum = _
      rw [unrestricted_profile_word_weight]

theorem log_ci_divisible_quotient_weight (profile : NumericCycleProfile) (d : Nat) (positive : 0 < d)
    (divides : NumericCycleProfileDivisible profile d) :
    numericCycleProfileWeight (numericCycleProfileQuotient profile d positive) = numericCycleProfileWeight profile / d := by
  have same := numeric_cycle_profile_weight_invariant
    (logCiDilatedProfile (numericCycleProfileQuotient profile d positive) d positive) profile
    (log_ci_divisible_profile_restore_inventory profile d positive divides)
  rw [log_ci_dilated_profile_weight] at same
  have divided := congrArg (fun value => value / d) same
  rw [Nat.mul_div_cancel_left _ positive] at divided
  exact divided

theorem log_ci_divisible_profile_weight_divides (profile : NumericCycleProfile) (d : Nat) (positive : 0 < d)
    (divides : NumericCycleProfileDivisible profile d) : d ∣ numericCycleProfileWeight profile := by
  have same := numeric_cycle_profile_weight_invariant
    (logCiDilatedProfile (numericCycleProfileQuotient profile d positive) d positive) profile
    (log_ci_divisible_profile_restore_inventory profile d positive divides)
  rw [log_ci_dilated_profile_weight] at same
  exact same ▸ Nat.dvd_mul_right d (numericCycleProfileWeight (numericCycleProfileQuotient profile d positive))

theorem log_ci_word_member_le_weight (word : List Nat) (length : Nat) (member : length ∈ word) : length ≤ word.sum := by
  induction word with
  | nil => contradiction
  | cons first tail ih =>
    rw [List.sum_cons]
    cases List.mem_cons.mp member with
    | inl same => subst first; omega
    | inr member => have smaller := ih member; omega

theorem log_ci_occupied_length_le_profile_weight (profile : NumericCycleProfile) (length : Nat)
    (occupied : 0 < profile.multiplicity length) : length ≤ numericCycleProfileWeight profile := by
  have counted : 0 < (unrestrictedCycleProfileWord profile).count length := by
    rw [unrestricted_profile_word_multiplicity]
    exact occupied
  have member := List.count_pos_iff.mp counted
  exact Nat.le_trans (log_ci_word_member_le_weight _ length member) (Nat.le_of_eq (unrestricted_profile_word_weight profile))

def logCiProfilePartition (profile : NumericCycleProfile) (n : Nat)
    (weight : numericCycleProfileWeight profile = n) : CyclePartition n := by
  have outside : ∀ length, n < length → profile.multiplicity length = 0 := by
    intro length beyond
    by_cases occupied : 0 < profile.multiplicity length
    · have bounded := log_ci_occupied_length_le_profile_weight profile length occupied
      rw [weight] at bounded
      omega
    · omega
  let bounded : NumericCycleProfile := {
    bound := n
    multiplicity := profile.multiplicity
    zero := profile.zero
    outside := outside }
  exact ⟨profile.multiplicity, profile.zero, outside,
    (numeric_cycle_profile_weight_invariant bounded profile rfl).trans weight⟩

def logCiQuotientPartition (n d : Nat) (output : CyclePartition n) (positive : 0 < d)
    (divides : NumericCycleProfileDivisible (cyclePartitionNumericProfile n output) d) : CyclePartition (n / d) :=
  logCiProfilePartition (numericCycleProfileQuotient (cyclePartitionNumericProfile n output) d positive) (n / d)
    ((log_ci_divisible_quotient_weight (cyclePartitionNumericProfile n output) d positive divides).trans
      (congrArg (fun weight => weight / d) (cycle_partition_numeric_profile_weight n output)))

theorem log_ci_quotient_partition_inventory (n d : Nat) (output : CyclePartition n) (positive : 0 < d)
    (divides : NumericCycleProfileDivisible (cyclePartitionNumericProfile n output) d) :
    (logCiQuotientPartition n d output positive divides).val =
      (numericCycleProfileQuotient (cyclePartitionNumericProfile n output) d positive).multiplicity := rfl

theorem log_ci_source_quotient_partition_column_iff (n d : Nat) (output : CyclePartition n) (positive : 0 < d)
    (divides : NumericCycleProfileDivisible (cyclePartitionNumericProfile n output) d) (input : CyclePartition (n / d)) :
    logCiDilatedWord d (unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n / d) input)) =
      unrestrictedCycleProfileWord (cyclePartitionNumericProfile n output) ↔
        input = logCiQuotientPartition n d output positive divides := by
  rw [log_ci_source_profile_column_iff _ _ d positive]
  constructor
  · intro matching
    apply Subtype.ext
    exact matching.2.symm
  · intro same
    subst input
    exact ⟨divides, rfl⟩

theorem log_ci_source_impossible_divisor_column (n d row : Nat) (output : CyclePartition n) (positive : 0 < d)
    (absent : ¬NumericCycleProfileDivisible (cyclePartitionNumericProfile n output) d) (input : CyclePartition row) :
    logCiDilatedWord d (unrestrictedCycleProfileWord (cyclePartitionNumericProfile row input)) ≠
      unrestrictedCycleProfileWord (cyclePartitionNumericProfile n output) :=
  fun same => absent ((log_ci_source_profile_column_iff _ _ d positive).mp same).1

def logCiDilatedPartition (n d : Nat) (positive : 0 < d) (divides : d ∣ n)
    (input : CyclePartition (n / d)) : CyclePartition n :=
  logCiProfilePartition (logCiDilatedProfile (cyclePartitionNumericProfile (n / d) input) d positive) n
    ((log_ci_dilated_profile_weight _ d positive).trans
      ((congrArg (fun weight => d * weight) (cycle_partition_numeric_profile_weight (n / d) input)).trans
        (Nat.mul_div_cancel' divides)))

theorem log_ci_dilated_partition_complete_column (n d : Nat) (positive : 0 < d) (divides : d ∣ n)
    (input : CyclePartition (n / d)) :
    logCiDilatedWord d (unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n / d) input)) =
      unrestrictedCycleProfileWord (cyclePartitionNumericProfile n (logCiDilatedPartition n d positive divides input)) :=
  (log_ci_dilated_profile_column _ d positive).trans (ggf_profile_word_inventory_equal _ _ rfl)

theorem log_ci_profile_quotient_composition (profile : NumericCycleProfile) (d e : Nat)
    (dPositive : 0 < d) (ePositive : 0 < e) :
    (numericCycleProfileQuotient (numericCycleProfileQuotient profile d dPositive) e ePositive).multiplicity =
      (numericCycleProfileQuotient profile (d * e) (Nat.mul_pos dPositive ePositive)).multiplicity := by
  funext length
  change profile.multiplicity (d * (e * length)) = profile.multiplicity ((d * e) * length)
  rw [Nat.mul_assoc]

theorem log_ci_profile_quotient_divisibility_composition (profile : NumericCycleProfile) (d e : Nat)
    (dPositive : 0 < d) (_ePositive : 0 < e) :
    NumericCycleProfileDivisible profile (d * e) ↔ NumericCycleProfileDivisible profile d ∧
      NumericCycleProfileDivisible (numericCycleProfileQuotient profile d dPositive) e := by
  rw [log_ci_profile_divisible_all_lengths, log_ci_profile_divisible_all_lengths,
    log_ci_profile_divisible_all_lengths]
  constructor
  · intro divides
    refine ⟨?_, ?_⟩
    · intro length occupied
      exact Nat.dvd_trans (Nat.dvd_mul_right d e) (divides length occupied)
    · intro length occupied
      change 0 < profile.multiplicity (d * length) at occupied
      exact (Nat.mul_dvd_mul_iff_left dPositive).mp (divides (d * length) occupied)
  · intro factors length occupied
    have first := factors.1 length occupied
    have quotientOccupied : 0 < (numericCycleProfileQuotient profile d dPositive).multiplicity (length / d) := by
      change 0 < profile.multiplicity (d * (length / d))
      rw [Nat.mul_div_cancel' first]
      exact occupied
    exact Nat.mul_dvd_of_dvd_div first (factors.2 (length / d) quotientOccupied)

theorem log_ci_profile_quotient_unit_inventory (profile : NumericCycleProfile) :
    (numericCycleProfileQuotient profile 1 (by omega)).multiplicity = profile.multiplicity := by
  funext length
  change profile.multiplicity (1 * length) = _
  rw [Nat.one_mul]

end ReducibleFlow.Formal

