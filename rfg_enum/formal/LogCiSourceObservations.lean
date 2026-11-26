module
public import LogCiSourceExecution
public import FiniteWeightedObservationExt

@[expose] public section

/-! Complete keyed observation interface for the actual divisor loop.
It transports the entire primitive count model, not a finite term prefix. -/
namespace ReducibleFlow.Formal

theorem log_ci_source_coefficient_observation (primitive : List GgfWordTable) (n : Nat) (key : List Nat) :
    logCiSourceCoefficient primitive n key =
      IntPrefixSum n (fun index => if n % (index + 1) = 0 then
        weightedTableObservation (primitive.getD (n / (index + 1)) [])
          (fun word => if sortedMassList (word.map (fun x => x * (index + 1))) = key then
            logCiSourceFactor n (index + 1) else 0)
        else 0) := by
  unfold logCiSourceCoefficient
  apply int_prefix_sum_congr
  intro index _
  by_cases divides : n % (index + 1) = 0
  · rw [ite_eq_left divides, ite_eq_left divides]
    unfold weightedTableObservation
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry _
    dsimp only
    by_cases hit : sortedMassList (entry.fst.map (fun x => x * (index + 1))) = key
    · rw [ite_eq_left hit, ite_eq_left hit, Int.mul_comm]
    · rw [ite_eq_right hit, ite_eq_right hit, Int.mul_zero]
  · rw [ite_eq_right divides, ite_eq_right divides]

theorem log_ci_source_coefficient_complete_lookup_ext (first second : List GgfWordTable) (n : Nat)
    (same : ∀ row, 0 < row → row ≤ n → ∀ key,
      weightedTableLookup (first.getD row []) key = weightedTableLookup (second.getD row []) key)
    (key : List Nat) : logCiSourceCoefficient first n key = logCiSourceCoefficient second n key := by
  rw [log_ci_source_coefficient_observation, log_ci_source_coefficient_observation]
  apply int_prefix_sum_congr
  intro index bounded
  by_cases divides : n % (index + 1) = 0
  · rw [ite_eq_left divides, ite_eq_left divides]
    have bounds := log_ci_source_divisor_read_bounds n ⟨index, bounded⟩ divides
    exact weighted_table_lookup_observation_ext _ _ (same _ bounds.2.2.1 bounds.2.2.2) _
  · rw [ite_eq_right divides, ite_eq_right divides]

theorem log_ci_source_complete_normalized_divisor_coefficient (primitive : List GgfWordTable)
    (n : Nat) (key : List Nat) :
    logCiSourceCoefficient primitive n key =
      IntPrefixSum n (fun index => if n % (index + 1) = 0 then
        weightedTableObservation (primitive.getD (n / (index + 1)) [])
          (fun word => if sortedMassList (word.map (fun x => x * (index + 1))) = key then
            mobiusSource (index + 1) * (nativeFactorialDilationFactor n (index + 1) : Int) else 0)
        else 0) := by
  rw [log_ci_source_coefficient_observation]
  apply int_prefix_sum_congr
  intro index bounded
  by_cases divides : n % (index + 1) = 0
  · rw [ite_eq_left divides, ite_eq_left divides,
      log_ci_source_factor_exact n ⟨index, bounded⟩ divides]
  · rw [ite_eq_right divides, ite_eq_right divides]

end ReducibleFlow.Formal

