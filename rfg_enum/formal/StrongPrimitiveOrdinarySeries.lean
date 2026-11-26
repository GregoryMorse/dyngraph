module
public import IntegerExponentialInverse

@[expose] public section

/-! The ORIGINAL whole primitive class counts supply integer content for
log E. Its negative exponential equals the genuine positive SET count. -/
namespace ReducibleFlow.Formal

noncomputable def strongPrimitiveOrdinaryIntegerSeries (loops : Bool) : IntegerSeries :=
  fun n => ciSourceRowTotal (ggfProfileTable (rawStrongSingleOrbitProfileSeries loops) n)

theorem python_digraph_primitive_whole_integer_trace (loops : Bool) (bound row : Nat) (bounded : row ≤ bound) :
    ciSourceRowTotal ((pythonDigraphPrimitiveSource loops bound).getD row []) = strongPrimitiveOrdinaryIntegerSeries loops row := by
  have keys : ∀ key, weightedTableLookup ((pythonDigraphPrimitiveSource loops bound).getD row []) key =
      weightedTableLookup (ggfProfileTable (rawStrongSingleOrbitProfileSeries loops) row) key := by
    intro key
    have counted := strong_primitive_source_whole_count loops bound row (by omega) key
    rw [ggf_profile_levels_getter _ (bound + 1) row (by omega)] at counted
    exact (ggf_dictionary_lookup_model _ key (python_digraph_primitive_source_unique loops bound row (by omega))).symm.trans
      ((python_digraph_primitive_whole_native_getter loops bound row (by omega) key).trans counted)
  have observed := weighted_table_lookup_observation_ext _ _ keys (fun _ => 1)
  rw [ci_source_row_total_observation, ci_source_row_total_observation] at observed
  exact observed

theorem strong_primitive_integer_whole_normalized_log_E (loops : Bool) :
    normalizeExponentialSeries (strongPrimitiveOrdinaryIntegerSeries loops) =
      rationalSeriesLog (endpointOrdinaryContentTrace (endpointSignedSetContent loops)) := by
  funext n
  have counted := congrArg (fun value : Int => mkRat value (Factorial n))
    (python_digraph_primitive_whole_integer_trace loops n n (Nat.le_refl _))
  exact counted.symm.trans (python_digraph_primitive_ordinary_log_trace_getter loops n n (Nat.le_refl _))

theorem actual_E_negative_log_exponential_whole_inverse (loops : Bool) :
    rationalSeriesProduct (endpointOrdinaryContentTrace (endpointSignedSetContent loops))
      (rationalSeriesExp (fun n => -rationalSeriesLog (endpointOrdinaryContentTrace (endpointSignedSetContent loops)) n)) =
        rationalSeriesOne := by
  have inverse := normalized_exponential_negative_whole_inverse (strongPrimitiveOrdinaryIntegerSeries loops)
  rw [strong_primitive_integer_whole_normalized_log_E,
    rational_exp_log_unit_identity _ (endpoint_signed_ordinary_trace_zero loops)] at inverse
  exact inverse

theorem positive_strong_set_whole_negative_log_exponential (loops : Bool) :
    endpointOrdinaryContentTrace (endpointPositiveSetContent loops) =
      rationalSeriesExp (fun n => -rationalSeriesLog (endpointOrdinaryContentTrace (endpointSignedSetContent loops)) n) := by
  have unique := rational_unit_quotient_unique _ _ _ (endpoint_signed_ordinary_trace_zero loops)
    (actual_E_negative_log_exponential_whole_inverse loops)
  exact (endpoint_positive_set_ordinary_inverse_model loops).trans unique.symm

end ReducibleFlow.Formal

