module
public import EndpointOrdinaryTraceProducts
public import PythonDigraphStrongModels
public import FormalUnitDivision

@[expose] public section

/-! Genuine positive Strong SET ordinary inverse from actual counts, with
literal _inv_ggf/_unlabeled_ogf and full primitive-log cached row totals. -/
namespace ReducibleFlow.Formal

theorem endpoint_signed_ordinary_trace_zero (loops : Bool) :
    endpointOrdinaryContentTrace (endpointSignedSetContent loops) 0 = 1 := by
  unfold endpointOrdinaryContentTrace
  rw [endpoint_signed_content_class_series, (ggf_actual_empty_profile_tables loops).1]
  rfl

theorem endpoint_positive_set_ordinary_inverse_model (loops : Bool) :
    endpointOrdinaryContentTrace (endpointPositiveSetContent loops) =
      rationalUnitQuotient (endpointOrdinaryContentTrace (endpointSignedSetContent loops)) rationalSeriesOne :=
  rational_unit_quotient_unique _ _ _ (endpoint_signed_ordinary_trace_zero loops)
    (endpoint_actual_signed_positive_ordinary_inverse loops)

theorem python_digraph_inverse_entire_row_total (loops : Bool) (bound row : Nat) (bounded : row < bound + 1) :
    ciSourceRowTotal ((pythonDigraphInverseSource loops bound).getD row []) =
      ciSourceRowTotal (ggfProfileTable (endpointClassProfileSeries (endpointSignedSetContent loops)) row) := by
  have observed := weighted_table_lookup_observation_ext _ _ (fun key =>
    (ggf_dictionary_lookup_model _ key (python_digraph_inverse_source_unique loops bound row bounded)).symm.trans
      (python_digraph_inverse_whole_signed_profile_table loops bound row bounded key)) (fun _ => 1)
  rw [ci_source_row_total_observation, ci_source_row_total_observation] at observed
  exact observed

theorem python_digraph_inverse_ordinary_trace_getter (loops : Bool) (bound row : Nat) (bounded : row < bound + 1) :
    (unlabeledOgfSource (pythonDigraphInverseSource loops bound)).getD row 0 =
      endpointOrdinaryContentTrace (endpointSignedSetContent loops) row :=
  (ci_source_unlabeled_ogf_getter _ row (by rw [python_digraph_inverse_source_length]; exact bounded)).trans
    (congrArg (fun value : Int => mkRat value (Factorial row))
      (python_digraph_inverse_entire_row_total loops bound row bounded))

theorem primitive_log_source_native_whole_row_zero (input : List GgfWordTable) :
    ciSourceRowTotal ((primitiveLogSource input).getD 0 []) = 0 := by
  rw [primitive_log_source_zero_row]
  rfl

theorem primitive_log_source_native_whole_row_recurrence (input : List GgfWordTable) (n : Nat)
    (bounded : n + 1 < (primitiveLogSource input).length) :
    ciSourceRowTotal ((primitiveLogSource input).getD (n + 1) []) =
      primitiveLogSourceRowCoefficient input (primitiveLogSource input) (n + 1) := by
  rw [primitive_log_source_whole_cached_recurrence input n bounded]
  exact primitive_log_source_entire_row_total input (primitiveLogSource input) (n + 1)

theorem python_digraph_primitive_actual_whole_row_recurrence (loops : Bool) (bound n : Nat) (bounded : n + 1 < bound + 1) :
    ciSourceRowTotal ((pythonDigraphPrimitiveSource loops bound).getD (n + 1) []) =
      primitiveLogSourceRowCoefficient (pythonDigraphInverseSource loops bound) (pythonDigraphPrimitiveSource loops bound) (n + 1) :=
  primitive_log_source_native_whole_row_recurrence _ n (by
    change n + 1 < (pythonDigraphPrimitiveSource loops bound).length
    rw [python_digraph_primitive_source_length]
    exact bounded)

end ReducibleFlow.Formal

