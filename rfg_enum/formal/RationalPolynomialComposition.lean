module
public import RationalPolynomialScatter
public import SeseRationalIteration

@[expose] public section

/-! Stored cached powers and the literal coefficient accumulation schedule.
Each previous power is reused for one full row and one multiplication. -/
namespace ReducibleFlow.Formal

def rationalPolynomialCompositionRow (bound : Nat) (coefficient : Rat)
    (power values : RationalPolynomial) : RationalPolynomial :=
  (List.range (bound + 1)).foldl (fun stored k =>
    if rationalPolynomialRead power k = 0 then stored else
      rationalPolynomialAddAt stored k (coefficient * rationalPolynomialRead power k)) values

theorem rational_polynomial_composition_row_accumulate (bound : Nat) (coefficient : Rat)
    (power values : RationalPolynomial) :
    rationalPolynomialCompositionRow bound coefficient power values =
      rationalPolynomialAccumulate (List.range (bound + 1)) (fun k => k)
        (fun k => coefficient * rationalPolynomialRead power k) values := by
  unfold rationalPolynomialCompositionRow rationalPolynomialAccumulate
  have step : (fun stored k =>
      if rationalPolynomialRead power k = 0 then stored else
        rationalPolynomialAddAt stored k (coefficient * rationalPolynomialRead power k)) =
      (fun stored k => rationalPolynomialAddAt stored k (coefficient * rationalPolynomialRead power k)) := by
    funext stored k
    by_cases empty : rationalPolynomialRead power k = 0
    · simp only [empty, ite_true, Rat.mul_zero, rational_polynomial_add_zero]
    · rw [ite_eq_right empty]
  rw [step]

theorem rational_polynomial_composition_row_models (bound : Nat) (coefficient : Rat)
    (power values : RationalPolynomial) (powerSeries valueSeries : RationalSeries)
    (powerModel : RationalPolynomialModels bound power powerSeries)
    (valueModel : RationalPolynomialModels bound values valueSeries) :
    RationalPolynomialModels bound (rationalPolynomialCompositionRow bound coefficient power values)
      (fun n => valueSeries n + coefficient * powerSeries n) := by
  rw [rational_polynomial_composition_row_accumulate]
  constructor
  · exact (rational_polynomial_accumulate_length _ _ _ _).trans valueModel.1
  · intro n bounded
    rw [rational_polynomial_accumulate_read _ _ _ _ _ (by rw [valueModel.1]; omega),
      valueModel.2 n bounded]
    have terms : ∀ k ∈ List.range (bound + 1),
        (if n = k then coefficient * rationalPolynomialRead power k else 0) =
          (if n = k then coefficient * powerSeries n else 0) := by
      intro k _
      by_cases same : n = k
      · subst k
        rw [powerModel.2 n bounded]
      · simp only [same, ite_false]
    rw [List.map_congr_left terms, rational_range_single _ _ (by omega)]

def rationalCompositionPartial (steps : Nat) (outer inner : RationalSeries) : RationalSeries :=
  fun n => ((List.range steps).map (fun b => outer b * rationalSeriesPower inner b n)).sum

theorem rational_composition_partial_zero (outer inner : RationalSeries) :
    rationalCompositionPartial 0 outer inner = fun _ => 0 := rfl

theorem rational_composition_partial_step (steps : Nat) (outer inner : RationalSeries) :
    rationalCompositionPartial (steps + 1) outer inner =
      fun n => rationalCompositionPartial steps outer inner n + outer steps * rationalSeriesPower inner steps n := by
  funext n
  simp only [rationalCompositionPartial, List.range_succ, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]

theorem rational_composition_partial_bound (bound : Nat) (outer inner : RationalSeries) :
    rationalCompositionPartial (bound + 1) outer inner = rationalBoundedCompose bound outer inner := by
  funext n
  exact rational_range_fin_sum _ _

def rationalPolynomialCompositionStep (bound : Nat) (outer inner : RationalPolynomial)
    (stored : RationalPolynomial × RationalPolynomial) (b : Nat) :
    RationalPolynomial × RationalPolynomial :=
  let accumulated := rationalPolynomialCompositionRow bound (rationalPolynomialRead outer b) stored.1 stored.2
  let nextPower := rationalPolynomialScatter bound stored.1 inner
  (nextPower, accumulated)

def rationalPolynomialCompositionCache (bound : Nat) (outer inner : RationalPolynomial) :
    Nat → RationalPolynomial × RationalPolynomial
  | 0 => (rationalPolynomialOne bound, rationalPolynomialZero bound)
  | steps + 1 =>
    let stored := rationalPolynomialCompositionCache bound outer inner steps
    rationalPolynomialCompositionStep bound outer inner stored steps

theorem rational_polynomial_composition_cache_schedule (bound steps : Nat)
    (outer inner : RationalPolynomial) :
    rationalPolynomialCompositionCache bound outer inner steps =
      (List.range steps).foldl (rationalPolynomialCompositionStep bound outer inner)
        (rationalPolynomialOne bound, rationalPolynomialZero bound) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, rationalPolynomialCompositionCache, ih]

theorem rational_polynomial_composition_cache_models (bound steps : Nat)
    (outer inner : RationalPolynomial) (outerSeries innerSeries : RationalSeries)
    (outerModel : RationalPolynomialModels bound outer outerSeries)
    (innerModel : RationalPolynomialModels bound inner innerSeries)
    (zero : innerSeries 0 = 0) (bounded : steps ≤ bound + 1) :
    RationalPolynomialModels bound (rationalPolynomialCompositionCache bound outer inner steps).1
        (rationalSeriesPower innerSeries steps) ∧
      RationalPolynomialModels bound (rationalPolynomialCompositionCache bound outer inner steps).2
        (rationalCompositionPartial steps outerSeries innerSeries) := by
  induction steps with
  | zero =>
    exact ⟨rational_polynomial_one_models bound, rational_polynomial_zero_models bound⟩
  | succ steps ih =>
    have prior := ih (by omega)
    change RationalPolynomialModels bound
        (rationalPolynomialScatter bound (rationalPolynomialCompositionCache bound outer inner steps).1 inner)
        (rationalSeriesProduct (rationalSeriesPower innerSeries steps) innerSeries) ∧
      RationalPolynomialModels bound
        (rationalPolynomialCompositionRow bound (rationalPolynomialRead outer steps)
          (rationalPolynomialCompositionCache bound outer inner steps).1
          (rationalPolynomialCompositionCache bound outer inner steps).2)
        (rationalCompositionPartial (steps + 1) outerSeries innerSeries)
    constructor
    · exact rational_polynomial_scatter_models bound _ _ _ _ prior.1 innerModel zero
    · rw [rational_composition_partial_step, outerModel.2 steps (by omega)]
      exact rational_polynomial_composition_row_models bound _ _ _ _ _ prior.1 prior.2

def rationalPolynomialCompose (bound : Nat) (outer inner : RationalPolynomial) : RationalPolynomial :=
  (rationalPolynomialCompositionCache bound outer inner (bound + 1)).2

theorem rational_polynomial_compose_models (bound : Nat)
    (outer inner : RationalPolynomial) (outerSeries innerSeries : RationalSeries)
    (outerModel : RationalPolynomialModels bound outer outerSeries)
    (innerModel : RationalPolynomialModels bound inner innerSeries) (zero : innerSeries 0 = 0) :
    RationalPolynomialModels bound (rationalPolynomialCompose bound outer inner)
      (rationalBoundedCompose bound outerSeries innerSeries) := by
  rw [← rational_composition_partial_bound]
  exact (rational_polynomial_composition_cache_models bound (bound + 1) outer inner
    outerSeries innerSeries outerModel innerModel zero (Nat.le_refl _)).2

end ReducibleFlow.Formal

