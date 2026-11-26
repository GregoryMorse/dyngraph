module
public import OrdinaryLogSourceExecution

@[expose] public section

/-! Whole literal _unlabeled_ogf(_prim_log(inp)) = _ser_log(_unlabeled_ogf(inp)),
and the actual Python digraph input/primitive tables at every bound/order. -/
namespace ReducibleFlow.Formal

theorem ci_source_unlabeled_ogf_whole_models (bound : Nat) (input : List GgfWordTable)
    (size : input.length = bound + 1) :
    RationalPolynomialModels bound (unlabeledOgfSource input) (ciSourceOrdinaryCoefficient input) :=
  ⟨(unlabeled_ogf_source_length input).trans size,
    fun row within => ci_source_unlabeled_ogf_getter input row (by rw [size]; omega)⟩

theorem primitive_log_unlabeled_ogf_whole_models (bound : Nat) (input : List GgfWordTable)
    (size : input.length = bound + 1) :
    RationalPolynomialModels bound (unlabeledOgfSource (primitiveLogSource input))
      (rationalSeriesLog (ciSourceOrdinaryCoefficient input)) := by
  have length : (primitiveLogSource input).length = bound + 1 := by
    rw [primitive_log_source_length, size]
    omega
  constructor
  · exact (unlabeled_ogf_source_length _).trans length
  · intro row within
    have valid : row < (primitiveLogSource input).length := by rw [length]; omega
    exact (ci_source_unlabeled_ogf_getter _ row valid).trans
      (primitive_log_native_whole_ordinary_log input row valid)

theorem primitive_log_actual_whole_scalar_source (bound : Nat) (input : List GgfWordTable)
    (size : input.length = bound + 1) :
    unlabeledOgfSource (primitiveLogSource input) = ordinaryLogSource (unlabeledOgfSource input) := by
  have primitive := primitive_log_unlabeled_ogf_whole_models bound input size
  have scalar := ordinary_log_source_whole_models bound (unlabeledOgfSource input) _
    (ci_source_unlabeled_ogf_whole_models bound input size)
  apply List.ext_getElem
  · exact primitive.1.trans scalar.1.symm
  · intro row left right
    have within : row ≤ bound := by rw [primitive.1] at left; omega
    exact (List.getElem_eq_getD 0 (h := left)).trans
      ((primitive.2 row within).trans ((scalar.2 row within).symm.trans (List.getElem_eq_getD 0 (h := right)).symm))

theorem python_digraph_inverse_ordinary_trace_models (loops : Bool) (bound : Nat) :
    RationalPolynomialModels bound (unlabeledOgfSource (pythonDigraphInverseSource loops bound))
      (endpointOrdinaryContentTrace (endpointSignedSetContent loops)) :=
  ⟨(unlabeled_ogf_source_length _).trans (python_digraph_inverse_source_length loops bound),
    fun row within => python_digraph_inverse_ordinary_trace_getter loops bound row (by omega)⟩

theorem python_digraph_primitive_actual_scalar_source (loops : Bool) (bound : Nat) :
    unlabeledOgfSource (pythonDigraphPrimitiveSource loops bound) =
      ordinaryLogSource (unlabeledOgfSource (pythonDigraphInverseSource loops bound)) :=
  primitive_log_actual_whole_scalar_source bound _ (python_digraph_inverse_source_length loops bound)

theorem python_digraph_primitive_ordinary_log_trace_models (loops : Bool) (bound : Nat) :
    RationalPolynomialModels bound (unlabeledOgfSource (pythonDigraphPrimitiveSource loops bound))
      (rationalSeriesLog (endpointOrdinaryContentTrace (endpointSignedSetContent loops))) := by
  rw [python_digraph_primitive_actual_scalar_source]
  exact ordinary_log_source_whole_models bound _ _ (python_digraph_inverse_ordinary_trace_models loops bound)

theorem python_digraph_primitive_ordinary_log_trace_getter (loops : Bool) (bound row : Nat) (bounded : row ≤ bound) :
    ciSourceOrdinaryCoefficient (pythonDigraphPrimitiveSource loops bound) row =
      rationalSeriesLog (endpointOrdinaryContentTrace (endpointSignedSetContent loops)) row :=
  (ci_source_unlabeled_ogf_getter _ row (by rw [python_digraph_primitive_source_length]; omega)).symm.trans
    ((python_digraph_primitive_ordinary_log_trace_models loops bound).2 row bounded)

end ReducibleFlow.Formal

