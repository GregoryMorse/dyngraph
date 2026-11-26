module
public import PythonDegreeEndpointOperands

@[expose] public section

/-! The ACTUAL inverse-Euler negative Strong table, literal Euler and full
Cauchy loop, followed by n=1 addition/n=2 subtraction/n=0 bootstrap writes.
All-order Fraction correspondence; integrality/extraction requires Burnside. -/
namespace ReducibleFlow.Formal

def pythonDegreeEndpointEulerSource (loops : Bool) (bound : Nat) : List Rat :=
  ordinaryEulerSource ((ordinaryInverseEulerSource
    (unlabeledOgfSource (pythonDigraphInverseSource loops bound))).map (fun value => -value))

def pythonDegreeEndpointProductSource (loops : Bool) (bound : Nat) : List Rat :=
  List.ofFn (fun n : Fin (bound + 1) => ((List.range (n.val + 1)).map (fun i =>
    (pythonDegreeEndpointEulerSource loops bound).getD i 0 *
      (unlabeledOgfSource (pythonDegreeEndpointBigSource loops bound)).getD (n.val - i) 0)).sum)

def pythonDegreeEndpointOneCorrection (loops : Bool) (bound : Nat) : List Rat :=
  let out := pythonDegreeEndpointProductSource loops bound
  if 1 ≤ bound then out.set 1 (out.getD 1 0 + 1) else out

def pythonDegreeEndpointTwoCorrection (loops : Bool) (bound : Nat) : List Rat :=
  let out := pythonDegreeEndpointOneCorrection loops bound
  if 2 ≤ bound then out.set 2 (out.getD 2 0 - 1) else out

def pythonDegreeEndpointFractionSource (loops : Bool) (bound : Nat) : List Rat :=
  (pythonDegreeEndpointTwoCorrection loops bound).set 0 1

noncomputable def degreeEndpointPublicOrdinaryTrace (loops : Bool) : RationalSeries :=
  fun n => if n = 0 then 1 else endpointOrdinaryContentTrace (degreeEndpointFivePlacementContent loops) n

theorem python_degree_endpoint_actual_Euler_whole_models (loops : Bool) (bound : Nat) :
    RationalPolynomialModels bound (pythonDegreeEndpointEulerSource loops bound)
      (endpointOrdinaryContentTrace (endpointPositiveSetContent loops)) := by
  unfold pythonDegreeEndpointEulerSource
  rw [← python_digraph_strong_actual_inverse_euler_whole_table]
  exact python_positive_strong_set_Euler_whole_native_models loops bound

theorem python_degree_endpoint_actual_product_whole_models (loops : Bool) (bound : Nat) :
    RationalPolynomialModels bound (pythonDegreeEndpointProductSource loops bound) (degreeEndpointOrdinaryMain loops) := by
  refine ⟨List.length_ofFn, ?_⟩
  intro n bounded
  change (pythonDegreeEndpointProductSource loops bound).getD n 0 = degreeEndpointOrdinaryMain loops n
  unfold pythonDegreeEndpointProductSource
  rw [← List.getElem_eq_getD (h := by rw [List.length_ofFn]; omega), List.getElem_ofFn, rational_range_fin_sum]
  unfold degreeEndpointOrdinaryMain rationalSeriesProduct
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have before : i.val ≤ bound := by have h := i.isLt; omega
  have complement : n - i.val ≤ bound := by omega
  have first := (python_degree_endpoint_actual_Euler_whole_models loops bound).2 i.val before
  have second := (python_degree_endpoint_actual_big_ordinary_models loops bound).2 (n - i.val) complement
  change (pythonDegreeEndpointEulerSource loops bound).getD i.val 0 = _ at first
  change (unlabeledOgfSource (pythonDegreeEndpointBigSource loops bound)).getD (n - i.val) 0 = _ at second
  rw [first, second]

theorem python_degree_endpoint_one_correction_length (loops : Bool) (bound : Nat) :
    (pythonDegreeEndpointOneCorrection loops bound).length = bound + 1 := by
  unfold pythonDegreeEndpointOneCorrection
  split <;> simp only [List.length_set, pythonDegreeEndpointProductSource, List.length_ofFn]

theorem python_degree_endpoint_two_correction_length (loops : Bool) (bound : Nat) :
    (pythonDegreeEndpointTwoCorrection loops bound).length = bound + 1 := by
  unfold pythonDegreeEndpointTwoCorrection
  split <;> simp only [List.length_set, python_degree_endpoint_one_correction_length]

theorem python_degree_endpoint_one_correction_whole_getter (loops : Bool) (bound n : Nat) (bounded : n ≤ bound) :
    (pythonDegreeEndpointOneCorrection loops bound).getD n 0 =
      degreeEndpointOrdinaryMain loops n + (if n = 1 then 1 else 0) := by
  unfold pythonDegreeEndpointOneCorrection
  dsimp only
  by_cases positive : 1 ≤ bound
  · rw [ite_eq_left positive]
    change rationalPolynomialRead ((pythonDegreeEndpointProductSource loops bound).set 1 _) n = _
    rw [standalone_everywhere_overwrite_read _ _ _ _ (by rw [(python_degree_endpoint_actual_product_whole_models loops bound).1]; omega)]
    by_cases one : n = 1
    · subst n
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact congrArg (fun value => value + 1) ((python_degree_endpoint_actual_product_whole_models loops bound).2 1 positive)
    · rw [ite_eq_right one, ite_eq_right one, Rat.add_zero]
      exact (python_degree_endpoint_actual_product_whole_models loops bound).2 n bounded
  · rw [ite_eq_right positive, ite_eq_right (by omega : n ≠ 1), Rat.add_zero]
    exact (python_degree_endpoint_actual_product_whole_models loops bound).2 n bounded

theorem python_degree_endpoint_two_correction_whole_getter (loops : Bool) (bound n : Nat) (bounded : n ≤ bound) :
    (pythonDegreeEndpointTwoCorrection loops bound).getD n 0 =
      degreeEndpointOrdinaryMain loops n + (if n = 1 then 1 else 0) - (if n = 2 then 1 else 0) := by
  unfold pythonDegreeEndpointTwoCorrection
  dsimp only
  by_cases positive : 2 ≤ bound
  · rw [ite_eq_left positive]
    change rationalPolynomialRead ((pythonDegreeEndpointOneCorrection loops bound).set 2 _) n = _
    rw [standalone_everywhere_overwrite_read _ _ _ _ (by rw [python_degree_endpoint_one_correction_length]; omega)]
    by_cases two : n = 2
    · subst n
      rw [ite_eq_left rfl, ite_eq_left rfl, python_degree_endpoint_one_correction_whole_getter loops bound 2 positive]
    · rw [ite_eq_right two, ite_eq_right two, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
      exact python_degree_endpoint_one_correction_whole_getter loops bound n bounded
  · rw [ite_eq_right positive, ite_eq_right (by omega : n ≠ 2), Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
    exact python_degree_endpoint_one_correction_whole_getter loops bound n bounded

theorem python_degree_endpoint_fraction_whole_models (loops : Bool) (bound : Nat) :
    RationalPolynomialModels bound (pythonDegreeEndpointFractionSource loops bound) (degreeEndpointPublicOrdinaryTrace loops) := by
  refine ⟨by rw [pythonDegreeEndpointFractionSource, List.length_set, python_degree_endpoint_two_correction_length], ?_⟩
  intro n bounded
  change rationalPolynomialRead ((pythonDegreeEndpointTwoCorrection loops bound).set 0 1) n = _
  rw [standalone_everywhere_overwrite_read _ _ _ _ (by rw [python_degree_endpoint_two_correction_length]; omega)]
  unfold degreeEndpointPublicOrdinaryTrace
  by_cases empty : n = 0
  · rw [ite_eq_left empty, ite_eq_left empty]
  · rw [ite_eq_right empty, ite_eq_right empty, degree_endpoint_whole_ordinary_literal_corrections]
    exact python_degree_endpoint_two_correction_whole_getter loops bound n bounded

end ReducibleFlow.Formal

