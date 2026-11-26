module
public import LogCiSourceObservations
public import PrimitiveLogStrongSetCounts

@[expose] public section

/-! Whole actual primitive graph counts are instantiated in the literal
_log_ci native divisor table. Final Strong count equality still requires
the Mobius cancellation law and full profile divisor inversion. -/
namespace ReducibleFlow.Formal

def strongLogCiSource (loops : Bool) (bound : Nat) : List GgfWordTable :=
  logCiSource (strongPrimitiveSourceInput loops bound)

theorem strong_log_ci_source_length (loops : Bool) (bound : Nat) :
    (strongLogCiSource loops bound).length = bound + 1 := by
  rw [strongLogCiSource, log_ci_source_length, strong_primitive_source_input_length]
  omega

theorem strong_log_ci_source_zero_row (loops : Bool) (bound : Nat) :
    (strongLogCiSource loops bound).getD 0 [] = [([], 0)] := log_ci_source_zero_row _

theorem strong_log_ci_source_output_unique (loops : Bool) (bound row : Nat) (bounded : row < bound + 1) :
    (((strongLogCiSource loops bound).getD row []).map Prod.fst).Nodup :=
  log_ci_source_output_unique _ row
    (by change row < (strongLogCiSource loops bound).length; rw [strong_log_ci_source_length]; exact bounded)

theorem strong_log_ci_source_actual_primitive_divisor_getter (loops : Bool) (bound n : Nat)
    (bounded : n + 1 < bound + 1) (key : List Nat) :
    ggfDictionaryLookup ((strongLogCiSource loops bound).getD (n + 1) []) key =
      logCiSourceCoefficient (ggfProfileLevels (rawStrongSingleOrbitProfileSeries loops) (bound + 1)) (n + 1) key := by
  rw [show strongLogCiSource loops bound = logCiSource (strongPrimitiveSourceInput loops bound) from rfl,
    log_ci_source_complete_native_selector _ n (by
      change n + 1 < (strongLogCiSource loops bound).length
      rw [strong_log_ci_source_length]
      exact bounded)]
  apply log_ci_source_coefficient_complete_lookup_ext
  intro row _ within word
  have valid : row < bound + 1 := by omega
  exact (ggf_dictionary_lookup_model ((strongPrimitiveSource loops bound).getD row []) word
    (strong_primitive_source_output_unique loops bound row valid)).symm.trans
      (strong_primitive_source_whole_count loops bound row valid word)

theorem strong_log_ci_source_actual_normalized_divisor_getter (loops : Bool) (bound n : Nat)
    (bounded : n + 1 < bound + 1) (key : List Nat) :
    ggfDictionaryLookup ((strongLogCiSource loops bound).getD (n + 1) []) key =
      IntPrefixSum (n + 1) (fun index => if (n + 1) % (index + 1) = 0 then
        weightedTableObservation
          ((ggfProfileLevels (rawStrongSingleOrbitProfileSeries loops) (bound + 1)).getD ((n + 1) / (index + 1)) [])
          (fun word => if sortedMassList (word.map (fun x => x * (index + 1))) = key then
            mobiusSource (index + 1) * (nativeFactorialDilationFactor (n + 1) (index + 1) : Int) else 0)
        else 0) := by
  rw [strong_log_ci_source_actual_primitive_divisor_getter loops bound n bounded,
    log_ci_source_complete_normalized_divisor_coefficient]

end ReducibleFlow.Formal

