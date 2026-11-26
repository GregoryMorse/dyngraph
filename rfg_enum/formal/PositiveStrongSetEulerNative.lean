module
public import StrongPrimitiveOrdinarySeries

@[expose] public section

/-! Genuine whole positive Strong SET ordinary count = Euler(actual Strong),
with the ACTUAL original Python Strong input and full native Euler tables. -/
namespace ReducibleFlow.Formal

theorem rational_sum_map_negative {A : Type} (labels : List A) (term : A → Rat) :
    (labels.map (fun a => -term a)).sum = -(labels.map term).sum := by
  induction labels with
  | nil => exact Rat.neg_zero.symm
  | cons a labels ih => simp only [List.map_cons, List.sum_cons, ih, Rat.neg_add]

theorem rational_euler_log_negative (content : RationalSeries) :
    rationalEulerLogTrace (fun n => -content n) = fun n => -rationalEulerLogTrace content n := by
  funext n
  unfold rationalEulerLogTrace rationalDivisorTrace
  have terms : ∀ i : Fin n,
      (if n % (i.val + 1) = 0 then mkRat 1 (i.val + 1) * -content (n / (i.val + 1)) else 0) =
        -(if n % (i.val + 1) = 0 then mkRat 1 (i.val + 1) * content (n / (i.val + 1)) else 0) := by
    intro i
    by_cases divides : n % (i.val + 1) = 0
    · rw [ite_eq_left divides, ite_eq_left divides, Rat.mul_neg]
    · rw [ite_eq_right divides, ite_eq_right divides, Rat.neg_zero]
  rw [congrArg List.sum (List.map_congr_left (fun i _ => terms i)), rational_sum_map_negative]

theorem genuine_strong_whole_euler_log_identity (loops : Bool) :
    rationalEulerLogTrace (strongOrdinaryContentTrace loops) =
      fun n => -rationalSeriesLog (endpointOrdinaryContentTrace (endpointSignedSetContent loops)) n := by
  rw [strong_whole_ordinary_mobius_log_identity, rational_euler_log_negative,
    rational_euler_mobius_complete_inverse _ (rational_log_zero _)]

theorem positive_strong_set_whole_Euler_count_identity (loops : Bool) :
    endpointOrdinaryContentTrace (endpointPositiveSetContent loops) = rationalEulerSeries (strongOrdinaryContentTrace loops) := by
  rw [rationalEulerSeries, genuine_strong_whole_euler_log_identity]
  exact positive_strong_set_whole_negative_log_exponential loops

theorem python_positive_strong_set_Euler_whole_native_models (loops : Bool) (bound : Nat) :
    RationalPolynomialModels bound (ordinaryEulerSource (unlabeledOgfSource (pythonDigraphStrongSource loops bound)))
      (endpointOrdinaryContentTrace (endpointPositiveSetContent loops)) := by
  rw [positive_strong_set_whole_Euler_count_identity]
  exact ordinary_euler_whole_models bound _ _ (python_digraph_strong_ordinary_trace_models loops bound)

theorem python_positive_strong_set_Euler_whole_native_getter (loops : Bool) (bound row : Nat) (bounded : row ≤ bound) :
    (ordinaryEulerSource (unlabeledOgfSource (pythonDigraphStrongSource loops bound))).getD row 0 =
      endpointOrdinaryContentTrace (endpointPositiveSetContent loops) row :=
  (python_positive_strong_set_Euler_whole_native_models loops bound).2 row bounded

theorem python_positive_strong_set_Euler_whole_empty_getter (loops : Bool) (bound : Nat) :
    (ordinaryEulerSource (unlabeledOgfSource (pythonDigraphStrongSource loops bound))).getD 0 0 = 1 := by
  rw [python_positive_strong_set_Euler_whole_native_getter loops bound 0 (Nat.zero_le _),
    positive_strong_set_whole_negative_log_exponential, rational_exp_zero]

end ReducibleFlow.Formal

