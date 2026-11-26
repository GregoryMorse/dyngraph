module
public import LogCiQuotientPartitions
public import LogCiSourceObservations

@[expose] public section

/-! Entire literal divisor-row observations on COMPLETE profile tables.
There is exactly one supported quotient cell, and all impossible columns
are zero. Unsupported output tuples have no hidden dilated source cell. -/
namespace ReducibleFlow.Formal

theorem log_ci_profile_table_supported_divisor (series : GgfProfileSeries) (n d : Nat)
    (output : CyclePartition n) (positive : 0 < d)
    (divides : NumericCycleProfileDivisible (cyclePartitionNumericProfile n output) d) (factor : Int) :
    weightedTableObservation (ggfProfileTable series (n / d))
      (fun word => if logCiDilatedWord d word = unrestrictedCycleProfileWord (cyclePartitionNumericProfile n output)
        then factor else 0) = factor * series (n / d) (logCiQuotientPartition n d output positive divides) := by
  classical
  unfold weightedTableObservation ggfProfileTable
  rw [List.map_map]
  have term : ∀ input : CyclePartition (n / d),
      series (n / d) input * (if logCiDilatedWord d (unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n / d) input)) =
          unrestrictedCycleProfileWord (cyclePartitionNumericProfile n output) then factor else 0) =
        if input = logCiQuotientPartition n d output positive divides then
          factor * series (n / d) (logCiQuotientPartition n d output positive divides) else 0 := by
    intro input
    by_cases matching : input = logCiQuotientPartition n d output positive divides
    · rw [ite_eq_left matching, ite_eq_left ((log_ci_source_quotient_partition_column_iff n d output positive divides input).mpr matching), matching, Int.mul_comm]
    · rw [ite_eq_right matching, ite_eq_right (fun same => matching
        ((log_ci_source_quotient_partition_column_iff n d output positive divides input).mp same)), Int.mul_zero]
  have changed := congrArg List.sum (List.map_congr_left
    (l := (oeisArithmeticCyclePartitionListing (n / d)).elements) (fun input _ => term input))
  exact changed.trans (sum_map_single_integer (oeisArithmeticCyclePartitionListing (n / d)).nodup
    (logCiQuotientPartition n d output positive divides)
    ((oeisArithmeticCyclePartitionListing (n / d)).complete _) (factor * series (n / d) _))

theorem log_ci_profile_table_impossible_divisor (series : GgfProfileSeries) (n d row : Nat)
    (output : CyclePartition n) (positive : 0 < d)
    (absent : ¬NumericCycleProfileDivisible (cyclePartitionNumericProfile n output) d) (factor : Int) :
    weightedTableObservation (ggfProfileTable series row)
      (fun word => if logCiDilatedWord d word = unrestrictedCycleProfileWord (cyclePartitionNumericProfile n output)
        then factor else 0) = 0 := by
  classical
  unfold weightedTableObservation ggfProfileTable
  rw [List.map_map]
  have changed := congrArg List.sum (List.map_congr_left
    (l := (oeisArithmeticCyclePartitionListing row).elements) (fun input _ =>
      show series row input * (if logCiDilatedWord d (unrestrictedCycleProfileWord (cyclePartitionNumericProfile row input)) =
          unrestrictedCycleProfileWord (cyclePartitionNumericProfile n output) then factor else 0) = 0 by
        rw [ite_eq_right (log_ci_source_impossible_divisor_column n d row output positive absent input), Int.mul_zero]))
  exact changed.trans (sum_map_zero_integer _)

noncomputable def logCiProfileDivisorValue (series : GgfProfileSeries) (n d : Nat) (output : CyclePartition n)
    (positive : 0 < d) (factor : Int) : Int := by
  classical
  exact if divides : NumericCycleProfileDivisible (cyclePartitionNumericProfile n output) d then
    factor * series (n / d) (logCiQuotientPartition n d output positive divides) else 0

theorem log_ci_profile_table_complete_divisor_export (series : GgfProfileSeries) (n d : Nat)
    (output : CyclePartition n) (positive : 0 < d) (factor : Int) :
    weightedTableObservation (ggfProfileTable series (n / d))
      (fun word => if logCiDilatedWord d word = unrestrictedCycleProfileWord (cyclePartitionNumericProfile n output)
        then factor else 0) = logCiProfileDivisorValue series n d output positive factor := by
  classical
  unfold logCiProfileDivisorValue
  by_cases divides : NumericCycleProfileDivisible (cyclePartitionNumericProfile n output) d
  · rw [dite_eq_left divides]
    exact log_ci_profile_table_supported_divisor series n d output positive divides factor
  · rw [dite_eq_right divides]
    exact log_ci_profile_table_impossible_divisor series n d (n / d) output positive divides factor

theorem log_ci_profile_table_unsupported_output (series : GgfProfileSeries) (n d : Nat) (positive : 0 < d)
    (divides : d ∣ n) (key : List Nat)
    (unsupported : ∀ output : CyclePartition n,
      unrestrictedCycleProfileWord (cyclePartitionNumericProfile n output) ≠ key) (factor : Int) :
    weightedTableObservation (ggfProfileTable series (n / d))
      (fun word => if logCiDilatedWord d word = key then factor else 0) = 0 := by
  classical
  unfold weightedTableObservation ggfProfileTable
  rw [List.map_map]
  have changed := congrArg List.sum (List.map_congr_left
    (l := (oeisArithmeticCyclePartitionListing (n / d)).elements) (fun input _ =>
      show series (n / d) input * (if logCiDilatedWord d (unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n / d) input)) = key
        then factor else 0) = 0 by
        have absent : logCiDilatedWord d (unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n / d) input)) ≠ key :=
          fun same => unsupported (logCiDilatedPartition n d positive divides input)
            ((log_ci_dilated_partition_complete_column n d positive divides input).symm.trans same)
        rw [ite_eq_right absent, Int.mul_zero]))
  exact changed.trans (sum_map_zero_integer _)

end ReducibleFlow.Formal

