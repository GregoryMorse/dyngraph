module
public import StandaloneEverywhereInverse
public import SesePolynomialIteration

@[expose] public section

/-! The actual `flat_return_closed` stored tau fixed point: expser,
doubling/constant overwrite, pointwise subtraction, full multiplication,
zero-prefix slice and exactly N+1 passes. Integer normalization is derived
for every intermediate iterate before applying the expser bridge. -/
namespace ReducibleFlow.Formal

def standaloneEverywhereFactorials (bound : Nat) : List Nat :=
  (List.range (bound + 1)).map Factorial

theorem standalone_everywhere_factorials_getter (bound n : Nat) (bounded : n ≤ bound) :
    (standaloneEverywhereFactorials bound).getD n 0 = Factorial n := by
  unfold standaloneEverywhereFactorials
  rw [← List.getElem_eq_getD (h := by simp only [List.length_map, List.length_range]; omega),
    List.getElem_map, List.getElem_range]

theorem standalone_everywhere_map_models (bound : Nat) (values : RationalPolynomial)
    (series : RationalSeries) (action : Rat → Rat)
    (model : RationalPolynomialModels bound values series) :
    RationalPolynomialModels bound (values.map action) (fun n => action (series n)) := by
  constructor
  · simpa only [List.length_map] using model.1
  · intro n bounded
    unfold rationalPolynomialRead
    rw [← List.getElem_eq_getD (h := by simp only [List.length_map, model.1]; omega),
      List.getElem_map, List.getElem_eq_getD 0]
    change action (rationalPolynomialRead values n) = action (series n)
    rw [model.2 n bounded]

def standaloneEverywhereTwiceMinusOne (values : RationalPolynomial) : RationalPolynomial :=
  let doubled := values.map (fun value => 2 * value)
  doubled.set 0 (rationalPolynomialRead doubled 0 - 1)

theorem standalone_everywhere_twice_minus_one_models (bound : Nat)
    (values : RationalPolynomial) (series : RationalSeries)
    (model : RationalPolynomialModels bound values series) :
    RationalPolynomialModels bound (standaloneEverywhereTwiceMinusOne values)
      (fun n => 2 * series n - rationalSeriesOne n) := by
  have doubled := standalone_everywhere_map_models bound values series (fun value => 2 * value) model
  constructor
  · exact List.length_set.trans doubled.1
  · intro n bounded
    unfold standaloneEverywhereTwiceMinusOne
    rw [standalone_everywhere_overwrite_read _ _ _ _ (by rw [doubled.1]; omega)]
    by_cases same : n = 0
    · subst n
      rw [ite_eq_left rfl, doubled.2 0 (Nat.zero_le bound)]
      rfl
    · rw [ite_eq_right same, doubled.2 n bounded]
      simp only [rationalSeriesOne, same, ite_false, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

def standaloneEverywhereDifference (bound : Nat) (first second : RationalPolynomial) :
    RationalPolynomial :=
  (List.range (bound + 1)).map (fun k =>
    rationalPolynomialRead first k - rationalPolynomialRead second k)

theorem standalone_everywhere_difference_models (bound : Nat)
    (first second : RationalPolynomial) (left right : RationalSeries)
    (firstModel : RationalPolynomialModels bound first left)
    (secondModel : RationalPolynomialModels bound second right) :
    RationalPolynomialModels bound (standaloneEverywhereDifference bound first second)
      (fun n => left n - right n) := by
  constructor
  · simp only [standaloneEverywhereDifference, List.length_map, List.length_range]
  · intro n bounded
    unfold standaloneEverywhereDifference rationalPolynomialRead
    rw [← List.getElem_eq_getD (h := by simp only [List.length_map, List.length_range]; omega),
      List.getElem_map, List.getElem_range]
    change rationalPolynomialRead first n - rationalPolynomialRead second n = left n - right n
    rw [firstModel.2 n bounded, secondModel.2 n bounded]

def standaloneEverywhereTauIntegerIteration : Nat → IntegerSeries
  | 0 => fun _ => 0
  | fuel + 1 => seriesShift (flatSeriesRight (standaloneEverywhereTauIntegerIteration fuel))

theorem standalone_everywhere_tau_integer_zero (fuel : Nat) :
    standaloneEverywhereTauIntegerIteration fuel 0 = 0 := by
  cases fuel <;> rfl

theorem standalone_everywhere_tau_integer_normalized (fuel : Nat) :
    normalizeExponentialSeries (standaloneEverywhereTauIntegerIteration fuel) =
      oeisFlatRationalIteration fuel := by
  induction fuel with
  | zero =>
    funext n
    exact Rat.zero_mkRat (Factorial n)
  | succ fuel ih =>
    rw [standaloneEverywhereTauIntegerIteration, normalized_series_shift, normalized_flat_right, ih]
    rfl

def standaloneEverywhereTauStep (bound : Nat) (tau : RationalPolynomial) : RationalPolynomial :=
  let exponential := standaloneEverywhereExp bound tau
  let first := standaloneEverywhereTwiceMinusOne exponential
  let second := standaloneEverywhereDifference bound first tau
  rationalPolynomialShift bound (standaloneEverywhereMul bound first second)

theorem standalone_everywhere_tau_step_models (bound : Nat)
    (tau : RationalPolynomial) (integer : IntegerSeries)
    (model : RationalPolynomialModels bound tau (normalizeExponentialSeries integer))
    (zero : integer 0 = 0) :
    RationalPolynomialModels bound (standaloneEverywhereTauStep bound tau)
      (normalizeExponentialSeries (seriesShift (flatSeriesRight integer))) := by
  have exponential := standalone_everywhere_exp_normalized_models bound tau integer model zero
  have first := standalone_everywhere_twice_minus_one_models bound _ _ exponential
  have second := standalone_everywhere_difference_models bound _ tau _ _ first model
  have product := standalone_everywhere_mul_models bound _ _ _ _ first second
  have shifted := rational_polynomial_shift_models bound _ _ product
  rw [normalized_series_shift, normalized_flat_right]
  exact shifted

def standaloneEverywhereTauCache (bound : Nat) : Nat → RationalPolynomial
  | 0 => rationalPolynomialZero bound
  | fuel + 1 => standaloneEverywhereTauStep bound (standaloneEverywhereTauCache bound fuel)

theorem standalone_everywhere_tau_cache_schedule (bound fuel : Nat) :
    standaloneEverywhereTauCache bound fuel =
      (List.range fuel).foldl (fun stored _ => standaloneEverywhereTauStep bound stored)
        (rationalPolynomialZero bound) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, standaloneEverywhereTauCache, ih]

theorem standalone_everywhere_tau_cache_models (bound fuel : Nat) :
    RationalPolynomialModels bound (standaloneEverywhereTauCache bound fuel)
      (normalizeExponentialSeries (standaloneEverywhereTauIntegerIteration fuel)) := by
  induction fuel with
  | zero =>
    have zeroSeries : normalizeExponentialSeries (standaloneEverywhereTauIntegerIteration 0) =
        fun _ => 0 := by
      funext n
      exact Rat.zero_mkRat (Factorial n)
    rw [zeroSeries]
    exact rational_polynomial_zero_models bound
  | succ fuel ih =>
    exact standalone_everywhere_tau_step_models bound _ _ ih
      (standalone_everywhere_tau_integer_zero fuel)

def standaloneEverywhereTauTable (bound : Nat) : RationalPolynomial :=
  standaloneEverywhereTauCache bound (bound + 1)

theorem standalone_everywhere_tau_table_models (bound : Nat) :
    RationalPolynomialModels bound (standaloneEverywhereTauTable bound) oeisFlatNativeTau := by
  have iteration := standalone_everywhere_tau_cache_models bound (bound + 1)
  rw [standalone_everywhere_tau_integer_normalized] at iteration
  constructor
  · exact iteration.1
  · intro n bounded
    exact (iteration.2 n bounded).trans (oeis_flat_rational_iteration_prefix (bound + 1) n (by omega))

def standaloneEverywhereFlatSeriesTable (bound : Nat) : RationalPolynomial :=
  standaloneEverywhereExp bound (standaloneEverywhereTauTable bound)

theorem standalone_everywhere_flat_series_table_models (bound : Nat) :
    RationalPolynomialModels bound (standaloneEverywhereFlatSeriesTable bound)
      (rationalSeriesExp oeisFlatNativeTau) := by
  have iteration := standalone_everywhere_tau_cache_models bound (bound + 1)
  have exponential := standalone_everywhere_exp_normalized_models bound _ _ iteration
    (standalone_everywhere_tau_integer_zero (bound + 1))
  rw [standalone_everywhere_tau_integer_normalized] at exponential
  constructor
  · exact exponential.1
  · intro n bounded
    exact (exponential.2 n bounded).trans (rational_exp_prefix n _ _
      (fun j smaller => oeis_flat_rational_iteration_prefix (bound + 1) j (by omega)))

theorem standalone_everywhere_flat_series_table_count (bound n : Nat) (bounded : n ≤ bound) :
    rationalPolynomialRead (standaloneEverywhereFlatSeriesTable bound) n =
      mkRat (A400560EntryNumber n : Int) (Factorial n) := by
  rw [(standalone_everywhere_flat_series_table_models bound).2 n bounded]
  rw [← a400560_native_export]
  exact (a400560_normalized_export n).symm

end ReducibleFlow.Formal

