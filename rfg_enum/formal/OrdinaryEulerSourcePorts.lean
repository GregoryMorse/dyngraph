module
public import OrdinaryDivisorScatter

@[expose] public section

/-! Actual _euler_ogf and _inv_euler_ogf schedule/guard/log/exp ports.
Their entire valid request tables are proved; no positive SET model assumed. -/
namespace ReducibleFlow.Formal

def ordinaryEulerScatterSource (content : RationalPolynomial) : RationalPolynomial :=
  if content.length = 0 then [] else ordinaryDivisorScatter (content.length - 1) (fun _ => 1) content

def ordinaryEulerSource (content : RationalPolynomial) : RationalPolynomial :=
  ordinaryExpSource (ordinaryEulerScatterSource content)

def ordinaryInverseEulerRow (bound : Nat) (logged stored : RationalPolynomial) (i : Nat) : RationalPolynomial :=
  if mobiusSource i = 0 then stored else
    (List.range' 1 (bound / i)).foldl (fun cells k =>
      rationalPolynomialAddAt cells (k * i) (mkRat (mobiusSource i) i * rationalPolynomialRead logged k)) stored

def ordinaryInverseEulerSource (content : RationalPolynomial) : RationalPolynomial :=
  if content.length = 0 then [] else
    (List.range' 1 (content.length - 1)).foldl
      (ordinaryInverseEulerRow (content.length - 1) (ordinaryLogSource content))
      (rationalPolynomialZero (content.length - 1))

def rationalEulerLogTrace (content : RationalSeries) : RationalSeries := rationalDivisorTrace (fun _ => 1) content

def rationalEulerSeries (content : RationalSeries) : RationalSeries := rationalSeriesExp (rationalEulerLogTrace content)

def rationalInverseEulerSeries (content : RationalSeries) : RationalSeries :=
  rationalMobiusDivisorTrace (rationalSeriesLog content)

theorem ordinary_euler_scatter_empty_input : ordinaryEulerScatterSource [] = [] := rfl

theorem ordinary_inverse_euler_empty_input : ordinaryInverseEulerSource [] = [] := rfl

theorem ordinary_euler_literal_fraction_increment (value : Rat) (i : Nat) :
    mkRat 1 i * value = value / (i : Rat) := by
  simp only [Rat.mkRat_eq_div, Rat.intCast_one, Rat.div_def, Rat.mul_one, Rat.mul_comm]

theorem ordinary_euler_actual_fraction_schedule (bound : Nat) (content : RationalPolynomial)
    (size : content.length = bound + 1) :
    ordinaryEulerScatterSource content =
      (List.range' 1 bound).foldl (fun stored i =>
        (List.range' 1 (bound / i)).foldl (fun cells k =>
          rationalPolynomialAddAt cells (k * i) (rationalPolynomialRead content k / (i : Rat))) stored)
        (rationalPolynomialZero bound) := by
  unfold ordinaryEulerScatterSource
  rw [ite_eq_right (by rw [size]; omega), show content.length - 1 = bound from by rw [size]; omega]
  unfold ordinaryDivisorScatter
  apply congrArg (fun step => (List.range' 1 bound).foldl step (rationalPolynomialZero bound))
  funext stored i
  apply congrArg (fun step => (List.range' 1 (bound / i)).foldl step stored)
  funext cells k
  rw [ordinary_euler_literal_fraction_increment]

theorem ordinary_inverse_euler_actual_guard (bound : Nat) (logged stored : RationalPolynomial) (i : Nat) :
    ordinaryInverseEulerRow bound logged stored i =
      rationalPolynomialAccumulate (List.range' 1 (bound / i)) (fun k => k * i)
        (fun k => mkRat (mobiusSource i) i * rationalPolynomialRead logged k) stored := by
  unfold ordinaryInverseEulerRow
  by_cases zero : mobiusSource i = 0
  · rw [ite_eq_left zero]
    simp only [zero, Rat.zero_mkRat, Rat.zero_mul, rational_polynomial_accumulate_zero]
  · rw [ite_eq_right zero]
    rfl

theorem ordinary_inverse_euler_actual_schedule (bound : Nat) (content : RationalPolynomial)
    (size : content.length = bound + 1) :
    ordinaryInverseEulerSource content = ordinaryDivisorScatter bound mobiusSource (ordinaryLogSource content) := by
  unfold ordinaryInverseEulerSource
  rw [ite_eq_right (by rw [size]; omega), show content.length - 1 = bound from by rw [size]; omega]
  unfold ordinaryDivisorScatter
  apply congrArg (fun step => (List.range' 1 bound).foldl step (rationalPolynomialZero bound))
  funext stored i
  exact ordinary_inverse_euler_actual_guard bound (ordinaryLogSource content) stored i

theorem ordinary_euler_scatter_whole_models (bound : Nat) (content : RationalPolynomial) (series : RationalSeries)
    (model : RationalPolynomialModels bound content series) :
    RationalPolynomialModels bound (ordinaryEulerScatterSource content) (rationalEulerLogTrace series) := by
  unfold ordinaryEulerScatterSource
  rw [ite_eq_right (by rw [model.1]; omega), show content.length - 1 = bound from by rw [model.1]; omega]
  exact ordinary_divisor_scatter_whole_models bound (fun _ => 1) content series model

theorem ordinary_euler_whole_models (bound : Nat) (content : RationalPolynomial) (series : RationalSeries)
    (model : RationalPolynomialModels bound content series) :
    RationalPolynomialModels bound (ordinaryEulerSource content) (rationalEulerSeries series) :=
  ordinary_exp_source_whole_models bound _ _ (ordinary_euler_scatter_whole_models bound content series model)

theorem ordinary_inverse_euler_whole_models (bound : Nat) (content : RationalPolynomial) (series : RationalSeries)
    (model : RationalPolynomialModels bound content series) :
    RationalPolynomialModels bound (ordinaryInverseEulerSource content) (rationalInverseEulerSeries series) := by
  rw [ordinary_inverse_euler_actual_schedule bound content model.1]
  exact ordinary_divisor_scatter_whole_models bound mobiusSource _ _
    (ordinary_log_source_whole_models bound content series model)

theorem ordinary_euler_whole_getter (bound row : Nat) (content : RationalPolynomial) (series : RationalSeries)
    (model : RationalPolynomialModels bound content series) (bounded : row ≤ bound) :
    (ordinaryEulerSource content).getD row 0 = rationalEulerSeries series row :=
  (ordinary_euler_whole_models bound content series model).2 row bounded

theorem ordinary_inverse_euler_whole_getter (bound row : Nat) (content : RationalPolynomial) (series : RationalSeries)
    (model : RationalPolynomialModels bound content series) (bounded : row ≤ bound) :
    (ordinaryInverseEulerSource content).getD row 0 = rationalInverseEulerSeries series row :=
  (ordinary_inverse_euler_whole_models bound content series model).2 row bounded

theorem genuine_strong_whole_inverse_euler_identity (loops : Bool) :
    strongOrdinaryContentTrace loops = fun n =>
      -rationalInverseEulerSeries (endpointOrdinaryContentTrace (endpointSignedSetContent loops)) n :=
  strong_whole_ordinary_mobius_log_identity loops

end ReducibleFlow.Formal

