module
public import StandaloneEverywhereMultiplication
public import RationalPolynomialComposition

@[expose] public section

/-! Both literal `expser` implementations in the actual standalone PROGRAM.
The one-vector initialization, powers 1,...,N, multiplication before each
guarded coefficient row, and the full factorial denominators are retained. -/
namespace ReducibleFlow.Formal

def standaloneEverywhereExpFactorials : RationalSeries :=
  fun n => mkRat 1 (Factorial n)

theorem standalone_everywhere_exp_initial (content : RationalSeries) :
    rationalCompositionPartial 1 standaloneEverywhereExpFactorials content = rationalSeriesOne := by
  funext n
  change mkRat 1 1 * rationalSeriesOne n + 0 = rationalSeriesOne n
  rw [mk_rat_integer]
  simp only [Rat.intCast_one, Rat.one_mul, Rat.add_zero]

def standaloneEverywhereExpStep (bound : Nat) (content : RationalPolynomial)
    (stored : RationalPolynomial × RationalPolynomial) (exponent : Nat) :
    RationalPolynomial × RationalPolynomial :=
  let nextPower := standaloneEverywhereMul bound stored.1 content
  let accumulated := rationalPolynomialCompositionRow bound
    (mkRat 1 (Factorial exponent)) nextPower stored.2
  (nextPower, accumulated)

def standaloneEverywhereExpCache (bound : Nat) (content : RationalPolynomial) :
    Nat → RationalPolynomial × RationalPolynomial
  | 0 => (rationalPolynomialOne bound, rationalPolynomialOne bound)
  | steps + 1 =>
    standaloneEverywhereExpStep bound content
      (standaloneEverywhereExpCache bound content steps) (steps + 1)

theorem standalone_everywhere_exp_cache_schedule (bound steps : Nat)
    (content : RationalPolynomial) :
    standaloneEverywhereExpCache bound content steps =
      (List.range steps).foldl
        (fun stored k => standaloneEverywhereExpStep bound content stored (k + 1))
        (rationalPolynomialOne bound, rationalPolynomialOne bound) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, standaloneEverywhereExpCache, ih]

theorem standalone_everywhere_exp_source_schedule (bound steps : Nat)
    (content : RationalPolynomial) :
    standaloneEverywhereExpCache bound content steps =
      (List.range' 1 steps).foldl (standaloneEverywhereExpStep bound content)
        (rationalPolynomialOne bound, rationalPolynomialOne bound) := by
  rw [List.range'_eq_map_range, List.foldl_map, standalone_everywhere_exp_cache_schedule]
  simp only [Nat.add_comm 1]

theorem standalone_everywhere_exp_cache_models (bound steps : Nat)
    (content : RationalPolynomial) (series : RationalSeries)
    (model : RationalPolynomialModels bound content series) :
    RationalPolynomialModels bound (standaloneEverywhereExpCache bound content steps).1
        (rationalSeriesPower series steps) ∧
      RationalPolynomialModels bound (standaloneEverywhereExpCache bound content steps).2
        (rationalCompositionPartial (steps + 1) standaloneEverywhereExpFactorials series) := by
  induction steps with
  | zero =>
    rw [standalone_everywhere_exp_initial]
    exact ⟨rational_polynomial_one_models bound, rational_polynomial_one_models bound⟩
  | succ steps ih =>
    have next := standalone_everywhere_mul_models bound _ content _ series ih.1 model
    change RationalPolynomialModels bound
        (standaloneEverywhereMul bound (standaloneEverywhereExpCache bound content steps).1 content)
        (rationalSeriesProduct (rationalSeriesPower series steps) series) ∧
      RationalPolynomialModels bound
        (rationalPolynomialCompositionRow bound (mkRat 1 (Factorial (steps + 1)))
          (standaloneEverywhereMul bound (standaloneEverywhereExpCache bound content steps).1 content)
          (standaloneEverywhereExpCache bound content steps).2)
        (rationalCompositionPartial (steps + 1 + 1) standaloneEverywhereExpFactorials series)
    constructor
    · exact next
    · rw [rational_composition_partial_step]
      exact rational_polynomial_composition_row_models bound _ _ _ _ _ next ih.2

def standaloneEverywhereExp (bound : Nat) (content : RationalPolynomial) : RationalPolynomial :=
  (standaloneEverywhereExpCache bound content bound).2

theorem standalone_everywhere_exp_models (bound : Nat)
    (content : RationalPolynomial) (series : RationalSeries)
    (model : RationalPolynomialModels bound content series) (zero : series 0 = 0) :
    RationalPolynomialModels bound (standaloneEverywhereExp bound content)
      (rationalSeriesCompose standaloneEverywhereExpFactorials series) := by
  have accumulated := (standalone_everywhere_exp_cache_models bound bound content series model).2
  rw [rational_composition_partial_bound] at accumulated
  constructor
  · exact accumulated.1
  · intro n bounded
    exact (accumulated.2 n bounded).trans
      (rational_bounded_compose_coefficient bound n bounded _ _ zero)

theorem standalone_everywhere_exp_normalized_models (bound : Nat)
    (content : RationalPolynomial) (series : IntegerSeries)
    (model : RationalPolynomialModels bound content (normalizeExponentialSeries series))
    (zero : series 0 = 0) :
    RationalPolynomialModels bound (standaloneEverywhereExp bound content)
      (rationalSeriesExp (normalizeExponentialSeries series)) := by
  have normalizedZero : normalizeExponentialSeries series 0 = 0 := by
    change mkRat (series 0) 1 = 0
    rw [zero, Rat.zero_mkRat]
  have literal := standalone_everywhere_exp_models bound content _ model normalizedZero
  have composition := normalized_series_composition (fun _ => 1) series zero
  have bellExp : exponentialSeriesCompose (fun _ => 1) series = exponentialSeriesExp series := by
    funext n
    rw [exponential_compose_as_prefix]
    simp only [IntPrefixSum, finListing, exponentialSeriesExp, Int.mul_one]
  rw [bellExp] at composition
  change normalizeExponentialSeries (exponentialSeriesExp series) =
    rationalSeriesCompose standaloneEverywhereExpFactorials (normalizeExponentialSeries series) at composition
  rw [← composition, normalized_series_exp] at literal
  exact literal

end ReducibleFlow.Formal

