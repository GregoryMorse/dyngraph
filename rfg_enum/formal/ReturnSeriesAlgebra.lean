module
public import MarkedSubsetConvolution

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem exponential_product_scale_left (factor : Int) (first second : IntegerSeries) :
    exponentialSeriesProduct (fun n => factor * first n) second =
      fun n => factor * exponentialSeriesProduct first second n := by
  funext n
  unfold exponentialSeriesProduct
  have terms := congrArg List.sum (List.map_congr_left
    (l := List.finRange (n + 1)) (fun i _ => by
      change (Binomial n i.val : Int) * (factor * first i.val) * second (n - i.val) =
        factor * ((Binomial n i.val : Int) * first i.val * second (n - i.val))
      rw [← Int.mul_assoc, Int.mul_comm (Binomial n i.val : Int) factor, Int.mul_assoc,
        Int.mul_assoc]
      simp only [Int.mul_assoc]))
  exact terms.trans (sum_map_mul_left_integer _ factor _)

theorem exponential_product_scale_right (factor : Int) (first second : IntegerSeries) :
    exponentialSeriesProduct first (fun n => factor * second n) =
      fun n => factor * exponentialSeriesProduct first second n := by
  rw [exponential_product_commutative first, exponential_product_scale_left,
    exponential_product_commutative second first]

theorem exponential_product_subtract_left (first second third : IntegerSeries) :
    exponentialSeriesProduct (fun n => first n - second n) third =
      fun n => exponentialSeriesProduct first third n - exponentialSeriesProduct second third n := by
  have minus := exponential_product_scale_left (-1) second third
  simpa only [Int.neg_one_mul, Int.sub_eq_add_neg, exponential_product_add_left] using
    congrArg (fun last : IntegerSeries => fun n => exponentialSeriesProduct first third n + last n) minus

theorem exponential_product_shift_exchange (first second : IntegerSeries) :
    exponentialSeriesProduct first (seriesShift second) =
      exponentialSeriesProduct second (seriesShift first) := by
  calc
    exponentialSeriesProduct first (seriesShift second) =
        exponentialSeriesProduct (seriesShift second) first := exponential_product_commutative _ _
    _ = seriesShift (exponentialSeriesProduct second first) := exponential_product_shift_left _ _
    _ = seriesShift (exponentialSeriesProduct first second) := congrArg seriesShift (exponential_product_commutative _ _)
    _ = exponentialSeriesProduct (seriesShift first) second := (exponential_product_shift_left _ _).symm
    _ = exponentialSeriesProduct second (seriesShift first) := exponential_product_commutative _ _

def returnSeriesA (tau : IntegerSeries) : IntegerSeries :=
  fun n => 2 * exponentialSeriesExp tau n - exponentialSeriesOne n

def returnSeriesB (tau : IntegerSeries) : IntegerSeries := fun n => returnSeriesA tau n - tau n

def returnSeriesU (tau : IntegerSeries) : IntegerSeries :=
  exponentialSeriesProduct (returnSeriesB tau) (exponentialSeriesExp tau)

def returnSeriesDenominator (tau : IntegerSeries) : IntegerSeries :=
  fun n => returnSeriesA tau n - 2 * exponentialSeriesProduct tau (exponentialSeriesExp tau) n

def returnSeriesNumerator (tau : IntegerSeries) : IntegerSeries :=
  exponentialSeriesProduct (exponentialSeriesProduct tau (exponentialSeriesExp tau)) (returnSeriesA tau)

theorem actual_return_cone_shift : pointedConeSeries = seriesShift (returnSeriesA actualFlatTau) := by
  have shifted := pointed_cone_series_shift_identity
  rw [actual_flat_series_exponential] at shifted
  exact shifted

theorem actual_return_unmarked_kernel :
    exponentialSeriesProduct pointedConeSeries (returnSeriesU actualFlatTau) =
      exponentialSeriesProduct actualFlatTau (exponentialSeriesExp actualFlatTau) :=
  (exponential_product_associative _ _ _).symm.trans
    (congrArg (fun first : IntegerSeries => exponentialSeriesProduct first (exponentialSeriesExp actualFlatTau))
      actual_flat_tau_graft.symm)

theorem actual_marked_flat_linear_equation :
    actualMarkedFlatSeries = fun n =>
      exponentialSeriesProduct actualFlatTau (exponentialSeriesExp actualFlatTau) n +
        2 * exponentialSeriesProduct (seriesShift actualMarkedFlatSeries) (returnSeriesU actualFlatTau) n := by
  have equation : actualMarkedFlatSeries = exponentialSeriesProduct actualMarkedConeSeries
      (returnSeriesU actualFlatTau) := actual_marked_flat_series_return_kernel
  rw [actual_marked_cone_series_split, exponential_product_add_left,
    exponential_product_scale_left, actual_return_unmarked_kernel] at equation
  exact equation

theorem actual_return_feedback_balance :
    exponentialSeriesProduct (returnSeriesA actualFlatTau)
      (exponentialSeriesProduct (seriesShift actualMarkedFlatSeries) (returnSeriesU actualFlatTau)) =
      exponentialSeriesProduct actualMarkedFlatSeries
        (exponentialSeriesProduct actualFlatTau (exponentialSeriesExp actualFlatTau)) := by
  rw [← exponential_product_associative,
    exponential_product_shift_exchange, ← actual_return_cone_shift,
    exponential_product_associative, actual_return_unmarked_kernel]

/-- The denominator form of the manuscript's fraction is derived from
the actual marked-family identities. No division by G, which has zero
constant term, is used. -/
theorem actual_marked_flat_denominator_identity :
    exponentialSeriesProduct (returnSeriesDenominator actualFlatTau) actualMarkedFlatSeries =
      returnSeriesNumerator actualFlatTau := by
  have multiplied := congrArg (exponentialSeriesProduct (returnSeriesA actualFlatTau))
    actual_marked_flat_linear_equation
  rw [exponential_product_add_right, exponential_product_scale_right,
    actual_return_feedback_balance] at multiplied
  unfold returnSeriesDenominator returnSeriesNumerator
  rw [exponential_product_subtract_left, exponential_product_scale_left]
  have reverse := exponential_product_commutative
    (exponentialSeriesProduct actualFlatTau (exponentialSeriesExp actualFlatTau)) actualMarkedFlatSeries
  have numeratorReverse := exponential_product_commutative (returnSeriesA actualFlatTau)
    (exponentialSeriesProduct actualFlatTau (exponentialSeriesExp actualFlatTau))
  funext n
  have atOrder := congrArg (fun series : IntegerSeries => series n) multiplied
  have feedback := congrArg (fun series : IntegerSeries => series n) reverse
  have numerator := congrArg (fun series : IntegerSeries => series n) numeratorReverse
  dsimp only at atOrder feedback numerator ⊢
  omega

theorem return_denominator_unit (tau : IntegerSeries) (zero : tau 0 = 0) :
    returnSeriesDenominator tau 0 = 1 := by
  unfold returnSeriesDenominator returnSeriesA
  rw [exponential_product_zero, zero, exponential_series_exp_zero]
  rfl

end ReducibleFlow.Formal

