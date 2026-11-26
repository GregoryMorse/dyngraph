module
public import StandaloneEverywhereTau

@[expose] public section

/-! Complete stored return-formula assembly in actual `flat_return_closed`,
including its derived unit denominator and exact final integer extraction. -/
namespace ReducibleFlow.Formal

theorem standalone_everywhere_normalized_unit_quotient (denominator numerator : IntegerSeries)
    (unit : denominator 0 = 1) :
    normalizeExponentialSeries (exponentialUnitQuotient denominator numerator) =
      rationalUnitQuotient (normalizeExponentialSeries denominator) (normalizeExponentialSeries numerator) := by
  apply rational_unit_quotient_unique
  · change mkRat (denominator 0) 1 = 1
    rw [unit]
    exact mk_rat_integer 1
  · have equation := congrArg normalizeExponentialSeries
      (exponential_unit_quotient_product denominator numerator unit)
    rw [normalized_series_product] at equation
    exact equation

theorem standalone_everywhere_integer_unit_product (series : IntegerSeries) :
    exponentialSeriesProduct exponentialSeriesOne series = series := by
  funext n
  rw [exponential_product_as_prefix, int_prefix_sum_head]
  simp only [exponentialSeriesOne, ite_true, binomial_zero_column, Int.natCast_one,
    Int.one_mul, Nat.sub_zero, Nat.succ_ne_zero, ite_false, Int.mul_zero, Int.zero_mul]
  unfold IntPrefixSum
  rw [sum_map_zero_integer, Int.add_zero]

theorem standalone_everywhere_integer_inverse_product (denominator numerator : IntegerSeries)
    (unit : denominator 0 = 1) :
    exponentialSeriesProduct numerator (exponentialUnitQuotient denominator exponentialSeriesOne) =
      exponentialUnitQuotient denominator numerator := by
  apply exponential_unit_quotient_unique _ _ _ unit
  rw [← exponential_product_associative,
    exponential_product_commutative denominator numerator,
    exponential_product_associative,
    exponential_unit_quotient_product denominator exponentialSeriesOne unit,
    exponential_product_commutative numerator exponentialSeriesOne,
    standalone_everywhere_integer_unit_product]

def standaloneEverywhereReturnFormula (bound : Nat) (tau : RationalPolynomial) : RationalPolynomial :=
  let exponential := standaloneEverywhereExp bound tau
  let twice := standaloneEverywhereTwiceMinusOne exponential
  let treeForest := standaloneEverywhereMul bound tau exponential
  let denominator := standaloneEverywhereDifference bound twice (treeForest.map (fun value => 2 * value))
  let numerator := standaloneEverywhereMul bound treeForest twice
  let marked := standaloneEverywhereMul bound numerator (standaloneEverywhereInverse bound denominator)
  (List.range (bound + 1)).map (fun n =>
    rationalPolynomialRead exponential n + rationalPolynomialRead marked n)

theorem standalone_everywhere_return_formula_models (bound : Nat)
    (tau : RationalPolynomial) (integer : IntegerSeries)
    (model : RationalPolynomialModels bound tau (normalizeExponentialSeries integer))
    (zero : integer 0 = 0) :
    RationalPolynomialModels bound (standaloneEverywhereReturnFormula bound tau)
      (oeisReturnRationalFormula (normalizeExponentialSeries integer)) := by
  let exponential := standaloneEverywhereExp bound tau
  let twice := standaloneEverywhereTwiceMinusOne exponential
  let treeForest := standaloneEverywhereMul bound tau exponential
  let denominator := standaloneEverywhereDifference bound twice (treeForest.map (fun value => 2 * value))
  let numerator := standaloneEverywhereMul bound treeForest twice
  let marked := standaloneEverywhereMul bound numerator (standaloneEverywhereInverse bound denominator)
  have exponentialModel := standalone_everywhere_exp_normalized_models bound tau integer model zero
  rw [← normalized_series_exp] at exponentialModel
  have twiceModel := standalone_everywhere_twice_minus_one_models bound exponential _ exponentialModel
  have normalizedA : normalizeExponentialSeries (returnSeriesA integer) =
      fun n => 2 * normalizeExponentialSeries (exponentialSeriesExp integer) n - rationalSeriesOne n := by
    unfold returnSeriesA
    rw [normalized_series_subtract, normalized_series_scale, normalized_series_one]
    rfl
  rw [← normalizedA] at twiceModel
  have treeForestModel := standalone_everywhere_mul_models bound tau exponential _ _ model exponentialModel
  rw [← normalized_series_product] at treeForestModel
  have doubled := standalone_everywhere_map_models bound treeForest _ (fun value => 2 * value) treeForestModel
  have denominatorModel := standalone_everywhere_difference_models bound twice _ _ _ twiceModel doubled
  have normalizedDenominator : normalizeExponentialSeries (returnSeriesDenominator integer) =
      fun n => normalizeExponentialSeries (returnSeriesA integer) n -
        2 * normalizeExponentialSeries (exponentialSeriesProduct integer (exponentialSeriesExp integer)) n := by
    unfold returnSeriesDenominator
    rw [normalized_series_subtract, normalized_series_scale]
    rfl
  rw [← normalizedDenominator] at denominatorModel
  have unit := return_denominator_unit integer zero
  have rationalUnit : normalizeExponentialSeries (returnSeriesDenominator integer) 0 = 1 := by
    change mkRat (returnSeriesDenominator integer 0) 1 = 1
    rw [unit]
    exact mk_rat_integer 1
  have inverseModel := standalone_everywhere_inverse_models bound denominator _ denominatorModel rationalUnit
  rw [← normalized_series_one, ← standalone_everywhere_normalized_unit_quotient _ _ unit] at inverseModel
  have numeratorModel := standalone_everywhere_mul_models bound treeForest twice _ _ treeForestModel twiceModel
  rw [← normalized_series_product] at numeratorModel
  have markedModel := standalone_everywhere_mul_models bound numerator _ _ _ numeratorModel inverseModel
  rw [← normalized_series_product,
    standalone_everywhere_integer_inverse_product _ _ unit,
    standalone_everywhere_normalized_unit_quotient _ _ unit] at markedModel
  change RationalPolynomialModels bound marked
    (rationalUnitQuotient (normalizeExponentialSeries (returnSeriesDenominator integer))
      (normalizeExponentialSeries (returnSeriesNumerator integer))) at markedModel
  rw [normalized_return_denominator, normalized_return_numerator] at markedModel
  rw [normalized_series_exp] at exponentialModel
  constructor
  · simp only [standaloneEverywhereReturnFormula, List.length_map, List.length_range]
  · intro n bounded
    change rationalPolynomialRead ((List.range (bound + 1)).map (fun k =>
      rationalPolynomialRead exponential k + rationalPolynomialRead marked k)) n = _
    unfold rationalPolynomialRead
    rw [← List.getElem_eq_getD (h := by simp only [List.length_map, List.length_range]; omega),
      List.getElem_map, List.getElem_range]
    change rationalPolynomialRead exponential n + rationalPolynomialRead marked n = _
    rw [exponentialModel.2 n bounded, markedModel.2 n bounded]
    rfl

def standaloneEverywhereReturnSeriesTable (bound : Nat) : RationalPolynomial :=
  standaloneEverywhereReturnFormula bound (standaloneEverywhereTauTable bound)

theorem standalone_everywhere_return_series_table_models (bound : Nat) :
    RationalPolynomialModels bound (standaloneEverywhereReturnSeriesTable bound)
      (oeisReturnRationalFormula (oeisFlatRationalIteration (bound + 1))) := by
  have result := standalone_everywhere_return_formula_models bound _ _
    (standalone_everywhere_tau_cache_models bound (bound + 1))
    (standalone_everywhere_tau_integer_zero (bound + 1))
  rw [standalone_everywhere_tau_integer_normalized] at result
  exact result

theorem standalone_everywhere_return_series_table_count (bound n : Nat) (bounded : n ≤ bound) :
    rationalPolynomialRead (standaloneEverywhereReturnSeriesTable bound) n =
      mkRat (A400124EntryNumber n : Int) (Factorial n) := by
  have coefficient := a400124_rational_native_table_getter bound n bounded
  simp only [A400124RationalNativeTable, List.getElem_ofFn] at coefficient
  exact ((standalone_everywhere_return_series_table_models bound).2 n bounded).trans coefficient

def standaloneEverywhereReturnCountTable (bound : Nat) : List Nat :=
  let coefficients := standaloneEverywhereReturnSeriesTable bound
  let factorials := standaloneEverywhereFactorials bound
  (List.range (bound + 1)).map (fun n =>
    (rationalPolynomialRead coefficients n * (factorials.getD n 0 : Rat)).floor.toNat)

theorem standalone_everywhere_return_count_table_length (bound : Nat) :
    (standaloneEverywhereReturnCountTable bound).length = bound + 1 := by
  simp only [standaloneEverywhereReturnCountTable, List.length_map, List.length_range]

theorem standalone_everywhere_return_count_table_getter (bound n : Nat) (bounded : n ≤ bound) :
    (standaloneEverywhereReturnCountTable bound).getD n 0 = A400124EntryNumber n := by
  unfold standaloneEverywhereReturnCountTable
  rw [← List.getElem_eq_getD (h := by simp only [List.length_map, List.length_range]; omega),
    List.getElem_map, List.getElem_range,
    standalone_everywhere_factorials_getter bound n bounded,
    standalone_everywhere_return_series_table_count bound n bounded,
    Rat.mul_comm, oeis_factorial_normalized_count,
    ← Rat.intCast_natCast, Rat.floor_intCast, Int.toNat_natCast]

theorem standalone_everywhere_return_count_table_complete (bound : Nat) :
    standaloneEverywhereReturnCountTable bound = A400124NativeTable bound := by
  apply List.ext_getElem
  · rw [standalone_everywhere_return_count_table_length, a400124_native_table_length]
  · intro n first second
    have bounded : n ≤ bound := by rw [a400124_native_table_length] at second; omega
    rw [List.getElem_eq_getD 0, standalone_everywhere_return_count_table_getter bound n bounded,
      a400124_native_table_getter bound n bounded]

end ReducibleFlow.Formal

