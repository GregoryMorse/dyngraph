module
public import OrdinaryEulerSourcePorts

@[expose] public section

/-! Actual original E input through literal inverse Euler recovers the
ENTIRE negative genuine Strong ordinary table, including its empty-zero row. -/
namespace ReducibleFlow.Formal

theorem python_digraph_strong_ordinary_trace_models (loops : Bool) (bound : Nat) :
    RationalPolynomialModels bound (unlabeledOgfSource (pythonDigraphStrongSource loops bound))
      (strongOrdinaryContentTrace loops) := by
  constructor
  · exact (unlabeled_ogf_source_length _).trans (python_digraph_strong_source_length loops bound)
  · intro row bounded
    exact (ci_source_unlabeled_ogf_getter _ row (by rw [python_digraph_strong_source_length]; omega)).trans
      (python_digraph_strong_whole_ordinary_trace loops bound row bounded)

theorem python_digraph_inverse_euler_actual_E_models (loops : Bool) (bound : Nat) :
    RationalPolynomialModels bound
      (ordinaryInverseEulerSource (unlabeledOgfSource (pythonDigraphInverseSource loops bound)))
      (rationalInverseEulerSeries (endpointOrdinaryContentTrace (endpointSignedSetContent loops))) :=
  ordinary_inverse_euler_whole_models bound _ _ (python_digraph_inverse_ordinary_trace_models loops bound)

theorem python_digraph_inverse_euler_actual_negative_strong_getter (loops : Bool) (bound row : Nat) (bounded : row ≤ bound) :
    (ordinaryInverseEulerSource (unlabeledOgfSource (pythonDigraphInverseSource loops bound))).getD row 0 =
      -strongOrdinaryContentTrace loops row := by
  have actual := (python_digraph_inverse_euler_actual_E_models loops bound).2 row bounded
  rw [genuine_strong_whole_inverse_euler_identity, Rat.neg_neg]
  exact actual

theorem python_digraph_strong_actual_inverse_euler_whole_table (loops : Bool) (bound : Nat) :
    unlabeledOgfSource (pythonDigraphStrongSource loops bound) =
      (ordinaryInverseEulerSource (unlabeledOgfSource (pythonDigraphInverseSource loops bound))).map (fun value => -value) := by
  have strongModel := python_digraph_strong_ordinary_trace_models loops bound
  have inverseModel := python_digraph_inverse_euler_actual_E_models loops bound
  apply List.ext_getElem
  · rw [List.length_map, strongModel.1, inverseModel.1]
  · intro row left right
    have within : row ≤ bound := by rw [strongModel.1] at left; omega
    rw [List.getElem_map]
    have invWithin : row < (ordinaryInverseEulerSource (unlabeledOgfSource (pythonDigraphInverseSource loops bound))).length :=
      by rw [inverseModel.1]; omega
    rw [List.getElem_eq_getD 0 (h := left), List.getElem_eq_getD 0 (h := invWithin),
      python_digraph_inverse_euler_actual_negative_strong_getter loops bound row within, Rat.neg_neg]
    exact strongModel.2 row within

theorem python_digraph_inverse_euler_empty_content_getter (loops : Bool) (bound : Nat) :
    (ordinaryInverseEulerSource (unlabeledOgfSource (pythonDigraphInverseSource loops bound))).getD 0 0 = 0 := by
  rw [python_digraph_inverse_euler_actual_negative_strong_getter loops bound 0 (Nat.zero_le _),
    strong_ordinary_content_empty_zero, Rat.neg_zero]

end ReducibleFlow.Formal

