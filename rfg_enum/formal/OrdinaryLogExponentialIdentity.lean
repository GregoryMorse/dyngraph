module
public import StrongInverseEulerNative

@[expose] public section

/-! Unit-series interpretation of the written logarithm and exponential,
including the literal source-table round trip at every valid bound. -/
namespace ReducibleFlow.Formal

theorem rational_log_unit_differential (content : RationalSeries) (unit : content 0 = 1) :
    rationalSeriesDerivative content = rationalSeriesProduct (rationalSeriesDerivative (rationalSeriesLog content)) content := by
  funext n
  unfold rationalSeriesProduct rationalSeriesDerivative
  rw [List.finRange_succ_last, List.map_append, List.sum_append]
  simp only [List.map_map, Function.comp_def, Fin.val_castSucc, Fin.val_last,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.sub_self, unit, Rat.mul_one, Rat.add_zero]
  change (n + 1 : Nat) * content (n + 1) =
    ((List.finRange n).map (fun i => (i.val + 1 : Nat) * rationalSeriesLog content (i.val + 1) * content (n - i.val))).sum +
      (n + 1 : Nat) * rationalSeriesLog content (n + 1)
  rw [rationalSeriesLog, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.mul_assoc,
    Rat.mul_comm ((n + 1 : Nat) : Rat) (mkRat 1 (n + 1)),
    rational_reciprocal_nat_cancel (n + 1) (by omega), Rat.one_mul]
  rw [← Rat.sub_eq_add_neg, Rat.add_comm, Rat.sub_add_cancel]

theorem rational_exp_log_unit_identity (content : RationalSeries) (unit : content 0 = 1) :
    rationalSeriesExp (rationalSeriesLog content) = content :=
  (rational_exp_unique (rationalSeriesLog content) content unit (rational_log_unit_differential content unit)).symm

theorem ordinary_exp_log_actual_whole_table (bound : Nat) (content : RationalPolynomial) (series : RationalSeries)
    (model : RationalPolynomialModels bound content series) (unit : series 0 = 1) :
    ordinaryExpSource (ordinaryLogSource content) = content := by
  have exponential := ordinary_exp_source_whole_models bound (ordinaryLogSource content) _
    (ordinary_log_source_whole_models bound content series model)
  rw [rational_exp_log_unit_identity series unit] at exponential
  apply List.ext_getElem
  · exact exponential.1.trans model.1.symm
  · intro row left right
    have within : row ≤ bound := by rw [model.1] at right; omega
    exact (List.getElem_eq_getD 0 (h := left)).trans
      ((exponential.2 row within).trans ((model.2 row within).symm.trans (List.getElem_eq_getD 0 (h := right)).symm))

theorem python_digraph_E_actual_exp_log_whole_table (loops : Bool) (bound : Nat) :
    ordinaryExpSource (ordinaryLogSource (unlabeledOgfSource (pythonDigraphInverseSource loops bound))) =
      unlabeledOgfSource (pythonDigraphInverseSource loops bound) :=
  ordinary_exp_log_actual_whole_table bound _ _ (python_digraph_inverse_ordinary_trace_models loops bound)
    (endpoint_signed_ordinary_trace_zero loops)

end ReducibleFlow.Formal

