module
public import StandaloneEverywhereBlock
public import OeisFlatProductionRecurrence

@[expose] public section

/-! The actual `_wtop_table` weighted-forest producer. The in-place rhs
subtraction is retained, followed by its zero-prefix slice. Every integer
iterate is derived before using expser; N+1 passes give the entire W_top. -/
namespace ReducibleFlow.Formal

def standaloneEverywhereSubtractCache (first second : RationalPolynomial) :
    Nat → RationalPolynomial
  | 0 => first
  | steps + 1 =>
    let prior := standaloneEverywhereSubtractCache first second steps
    prior.set steps (rationalPolynomialRead prior steps - rationalPolynomialRead second steps)

theorem standalone_everywhere_subtract_cache_schedule (first second : RationalPolynomial)
    (steps : Nat) :
    standaloneEverywhereSubtractCache first second steps =
      (List.range steps).foldl (fun stored k =>
        stored.set k (rationalPolynomialRead stored k - rationalPolynomialRead second k)) first := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, standaloneEverywhereSubtractCache, ih]

theorem standalone_everywhere_subtract_cache_models (bound steps : Nat)
    (first second : RationalPolynomial) (left right : RationalSeries)
    (firstModel : RationalPolynomialModels bound first left)
    (secondModel : RationalPolynomialModels bound second right) (bounded : steps ≤ bound + 1) :
    RationalPolynomialModels bound (standaloneEverywhereSubtractCache first second steps)
      (fun n => if n < steps then left n - right n else left n) := by
  induction steps with
  | zero =>
    simpa only [standaloneEverywhereSubtractCache, Nat.not_lt_zero, ite_false] using firstModel
  | succ steps ih =>
    have prior := ih (by omega)
    constructor
    · exact List.length_set.trans prior.1
    · intro n nBound
      rw [standaloneEverywhereSubtractCache]
      dsimp only
      rw [standalone_everywhere_overwrite_read _ _ _ _ (by rw [prior.1]; omega)]
      by_cases same : n = steps
      · subst n
        rw [ite_eq_left rfl, prior.2 steps (by omega), secondModel.2 steps (by omega)]
        dsimp only
        simp only [Nat.lt_irrefl, ite_false, Nat.lt_add_one, ite_true]
      · rw [ite_eq_right same, prior.2 n nBound]
        dsimp only
        have supported : n < steps ↔ n < steps + 1 := by omega
        simp only [supported]

def standaloneEverywhereSubtractLoop (bound : Nat) (first second : RationalPolynomial) :
    RationalPolynomial := standaloneEverywhereSubtractCache first second (bound + 1)

theorem standalone_everywhere_subtract_loop_models (bound : Nat)
    (first second : RationalPolynomial) (left right : RationalSeries)
    (firstModel : RationalPolynomialModels bound first left)
    (secondModel : RationalPolynomialModels bound second right) :
    RationalPolynomialModels bound (standaloneEverywhereSubtractLoop bound first second)
      (fun n => left n - right n) := by
  have result := standalone_everywhere_subtract_cache_models bound (bound + 1) first second left right
    firstModel secondModel (Nat.le_refl _)
  constructor
  · exact result.1
  · intro n bounded
    exact (result.2 n bounded).trans (ite_eq_left (by omega))

def standaloneEverywhereForestIntegerIteration : Nat → IntegerSeries
  | 0 => fun _ => 0
  | fuel + 1 => seriesShift (oeisFlatForestChild (standaloneEverywhereForestIntegerIteration fuel))

theorem standalone_everywhere_forest_integer_zero (fuel : Nat) :
    standaloneEverywhereForestIntegerIteration fuel 0 = 0 := by
  cases fuel <;> rfl

theorem standalone_everywhere_forest_integer_prefix (fuel n : Nat) (bounded : n ≤ fuel) :
    standaloneEverywhereForestIntegerIteration fuel n = oeisFlatForestTree n := by
  induction fuel generalizing n with
  | zero =>
    have same : n = 0 := by omega
    subst n
    exact (shifted_series_zero oeisFlatForestChild (fun n => (n : Int))).symm
  | succ fuel ih =>
    cases n with
    | zero => exact (shifted_series_zero oeisFlatForestChild (fun n => (n : Int))).symm
    | succ n =>
      change (n + 1 : Nat) * oeisFlatForestChild (standaloneEverywhereForestIntegerIteration fuel) n = _
      rw [show oeisFlatForestTree (n + 1) = (n + 1 : Nat) * oeisFlatForestChild oeisFlatForestTree n from
        shifted_series_equation oeisFlatForestChild (fun n => (n : Int)) oeis_flat_forest_child_causal n]
      apply congrArg (fun value : Int => (n + 1 : Nat) * value)
      exact oeis_flat_forest_child_causal n _ _ (fun j smaller => ih j (by omega))

def standaloneEverywhereForestStep (bound : Nat) (tree : RationalPolynomial) : RationalPolynomial :=
  let exponential := standaloneEverywhereExp bound tree
  let rhs := standaloneEverywhereTwiceMinusOne exponential
  rationalPolynomialShift bound (standaloneEverywhereSubtractLoop bound rhs tree)

theorem standalone_everywhere_forest_step_models (bound : Nat)
    (tree : RationalPolynomial) (integer : IntegerSeries)
    (model : RationalPolynomialModels bound tree (normalizeExponentialSeries integer))
    (zero : integer 0 = 0) :
    RationalPolynomialModels bound (standaloneEverywhereForestStep bound tree)
      (normalizeExponentialSeries (seriesShift (oeisFlatForestChild integer))) := by
  have exponential := standalone_everywhere_exp_normalized_models bound tree integer model zero
  have rhs := standalone_everywhere_twice_minus_one_models bound _ _ exponential
  have subtracted := standalone_everywhere_subtract_loop_models bound _ tree _ _ rhs model
  have shifted := rational_polynomial_shift_models bound _ _ subtracted
  have normalized : normalizeExponentialSeries (oeisFlatForestChild integer) =
      fun n => 2 * rationalSeriesExp (normalizeExponentialSeries integer) n - rationalSeriesOne n -
        normalizeExponentialSeries integer n := by
    unfold oeisFlatForestChild
    rw [normalized_series_subtract, normalized_series_subtract, normalized_series_scale,
      normalized_series_exp, normalized_series_one]
    rfl
  rw [normalized_series_shift, normalized]
  exact shifted

def standaloneEverywhereForestCache (bound : Nat) : Nat → RationalPolynomial
  | 0 => rationalPolynomialZero bound
  | fuel + 1 => standaloneEverywhereForestStep bound (standaloneEverywhereForestCache bound fuel)

theorem standalone_everywhere_forest_cache_schedule (bound fuel : Nat) :
    standaloneEverywhereForestCache bound fuel =
      (List.range fuel).foldl (fun stored _ => standaloneEverywhereForestStep bound stored)
        (rationalPolynomialZero bound) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, standaloneEverywhereForestCache, ih]

theorem standalone_everywhere_forest_cache_models (bound fuel : Nat) :
    RationalPolynomialModels bound (standaloneEverywhereForestCache bound fuel)
      (normalizeExponentialSeries (standaloneEverywhereForestIntegerIteration fuel)) := by
  induction fuel with
  | zero =>
    have zeroSeries : normalizeExponentialSeries (standaloneEverywhereForestIntegerIteration 0) =
        fun _ => 0 := by funext n; exact Rat.zero_mkRat (Factorial n)
    rw [zeroSeries]
    exact rational_polynomial_zero_models bound
  | succ fuel ih =>
    exact standalone_everywhere_forest_step_models bound _ _ ih
      (standalone_everywhere_forest_integer_zero fuel)

def standaloneEverywhereForestSeriesTable (bound : Nat) : RationalPolynomial :=
  standaloneEverywhereExp bound (standaloneEverywhereForestCache bound (bound + 1))

theorem standalone_everywhere_forest_series_table_models (bound : Nat) :
    RationalPolynomialModels bound (standaloneEverywhereForestSeriesTable bound)
      (normalizeExponentialSeries oeisFlatAssemblyNative) := by
  have exponential := standalone_everywhere_exp_normalized_models bound _ _
    (standalone_everywhere_forest_cache_models bound (bound + 1))
    (standalone_everywhere_forest_integer_zero (bound + 1))
  constructor
  · exact exponential.1
  · intro n bounded
    unfold standaloneEverywhereForestSeriesTable
    rw [exponential.2 n bounded]
    have same : RationalSeriesAgreeThrough n
        (normalizeExponentialSeries (standaloneEverywhereForestIntegerIteration (bound + 1)))
        (normalizeExponentialSeries oeisFlatForestTree) := by
      intro j smaller
      unfold normalizeExponentialSeries
      rw [standalone_everywhere_forest_integer_prefix (bound + 1) j (by omega)]
    exact (rational_exp_prefix n _ _ same).trans (congrFun (normalized_series_exp oeisFlatForestTree) n).symm

theorem standalone_everywhere_forest_series_table_count (bound n : Nat) (bounded : n ≤ bound) :
    rationalPolynomialRead (standaloneEverywhereForestSeriesTable bound) n =
      mkRat (FocusTopNumber n : Int) (Factorial n) := by
  rw [(standalone_everywhere_forest_series_table_models bound).2 n bounded,
    oeis_flat_assembly_native_model]
  rfl

def standaloneEverywhereWtopFreshTable (bound : Nat) : List Nat :=
  let coefficients := standaloneEverywhereForestSeriesTable bound
  (List.range (bound + 1)).map (fun n =>
    (rationalPolynomialRead coefficients n * (Factorial n : Rat)).floor.toNat)

theorem standalone_everywhere_wtop_fresh_length (bound : Nat) :
    (standaloneEverywhereWtopFreshTable bound).length = bound + 1 := by
  simp only [standaloneEverywhereWtopFreshTable, List.length_map, List.length_range]

theorem standalone_everywhere_wtop_fresh_getter (bound n : Nat) (bounded : n ≤ bound) :
    (standaloneEverywhereWtopFreshTable bound).getD n 0 = FocusTopNumber n := by
  unfold standaloneEverywhereWtopFreshTable
  rw [← List.getElem_eq_getD (h := by simp only [List.length_map, List.length_range]; omega),
    List.getElem_map, List.getElem_range, standalone_everywhere_forest_series_table_count bound n bounded,
    Rat.mul_comm, oeis_factorial_normalized_count,
    ← Rat.intCast_natCast, Rat.floor_intCast, Int.toNat_natCast]

end ReducibleFlow.Formal

