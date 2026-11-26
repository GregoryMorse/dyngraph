module
public import ExponentialAssemblyBridge
public import BinomialKernel

@[expose] public section

namespace ReducibleFlow.Formal

def seriesDerivative (series : IntegerSeries) : IntegerSeries := fun n => series (n + 1)

theorem exponential_product_as_prefix (first second : IntegerSeries) (n : Nat) :
    exponentialSeriesProduct first second n = IntPrefixSum (n + 1)
      (fun i => (Binomial n i : Int) * first i * second (n - i)) := rfl

theorem exponential_product_zero (first second : IntegerSeries) :
    exponentialSeriesProduct first second 0 = first 0 * second 0 := by
  simp [exponentialSeriesProduct, Binomial, List.finRange_succ, List.finRange_zero]

theorem exponential_product_add_left (first second third : IntegerSeries) :
    exponentialSeriesProduct (fun n => first n + second n) third =
      fun n => exponentialSeriesProduct first third n + exponentialSeriesProduct second third n := by
  funext n
  unfold exponentialSeriesProduct
  simp only [Int.mul_add, Int.add_mul, sum_map_add_integer]

theorem exponential_product_add_right (first second third : IntegerSeries) :
    exponentialSeriesProduct first (fun n => second n + third n) =
      fun n => exponentialSeriesProduct first second n + exponentialSeriesProduct first third n := by
  funext n
  unfold exponentialSeriesProduct
  simp only [Int.mul_add, sum_map_add_integer]

theorem exponential_product_prefix_congr (n : Nat) (first second third fourth : IntegerSeries)
    (left : SeriesAgreeThrough n first third) (right : SeriesAgreeThrough n second fourth) :
    exponentialSeriesProduct first second n = exponentialSeriesProduct third fourth n := by
  unfold exponentialSeriesProduct
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [left i.val (by omega), right (n - i.val) (by omega)]

theorem exponential_product_derivative (first second : IntegerSeries) :
    seriesDerivative (exponentialSeriesProduct first second) =
      fun n => exponentialSeriesProduct (seriesDerivative first) second n +
        exponentialSeriesProduct first (seriesDerivative second) n := by
  funext n
  let tailWeight : Nat → Int := fun i => (Binomial n (i + 1) : Int) * first (i + 1) * second (n - i)
  let fullWeight : Nat → Int := fun i => (Binomial n i : Int) * first i * second (n + 1 - i)
  have omitted : fullWeight (n + 1) = 0 := by
    simp only [fullWeight, binomial_above n (n + 1) (by omega), Int.natCast_zero, Int.zero_mul]
  have truncate := int_prefix_sum_succ (n + 1) fullWeight
  rw [omitted, Int.add_zero] at truncate
  have split := int_prefix_sum_head (n + 1) fullWeight
  have shifted : IntPrefixSum (n + 1) (fun i => fullWeight (i + 1)) =
      IntPrefixSum (n + 1) tailWeight := by
    apply int_prefix_sum_congr
    intro i _
    simp only [fullWeight, tailWeight, Nat.add_sub_add_right]
  rw [shifted, truncate] at split
  have head : fullWeight 0 = first 0 * second (n + 1) := by
    simp only [fullWeight, binomial_zero_column, Int.natCast_one, Int.one_mul, Nat.sub_zero]
  rw [head] at split
  have unshifted : IntPrefixSum (n + 1) fullWeight =
      exponentialSeriesProduct first (seriesDerivative second) n := by
    rw [exponential_product_as_prefix]
    apply int_prefix_sum_congr
    intro i bound
    have subtract : n + 1 - i = n - i + 1 := by omega
    simp only [fullWeight, seriesDerivative, subtract]
  rw [unshifted] at split
  change exponentialSeriesProduct first second (n + 1) = _
  rw [exponential_product_as_prefix, int_prefix_sum_head]
  simp only [binomial_zero_column, Int.natCast_one, Int.one_mul, Nat.sub_zero]
  have pascal : IntPrefixSum (n + 1) (fun i =>
      (Binomial (n + 1) (i + 1) : Int) * first (i + 1) * second (n + 1 - (i + 1))) =
    exponentialSeriesProduct (seriesDerivative first) second n + IntPrefixSum (n + 1) tailWeight := by
    simp only [Binomial, Int.natCast_add, Int.add_mul, Nat.add_sub_add_right,
      int_prefix_sum_add]
    rfl
  rw [pascal]
  omega

/-- Associativity is derived from Pascal's rule and the Leibniz identity,
not from an assumed binomial convolution identity. -/
theorem exponential_product_associative_at (n : Nat) (first second third : IntegerSeries) :
    exponentialSeriesProduct (exponentialSeriesProduct first second) third n =
      exponentialSeriesProduct first (exponentialSeriesProduct second third) n := by
  induction n generalizing first second third with
  | zero => simp only [exponential_product_zero, Int.mul_assoc]
  | succ n ih =>
    have left := congrArg (fun series : IntegerSeries => series n)
      (exponential_product_derivative (exponentialSeriesProduct first second) third)
    have right := congrArg (fun series : IntegerSeries => series n)
      (exponential_product_derivative first (exponentialSeriesProduct second third))
    change exponentialSeriesProduct (exponentialSeriesProduct first second) third (n + 1) = _ at left
    change exponentialSeriesProduct first (exponentialSeriesProduct second third) (n + 1) = _ at right
    rw [exponential_product_derivative first second, exponential_product_add_left] at left
    rw [exponential_product_derivative second third, exponential_product_add_right] at right
    simp only at left right
    rw [left, right, ih (seriesDerivative first) second third, ih first (seriesDerivative second) third,
      ih first second (seriesDerivative third)]
    omega

theorem exponential_product_associative (first second third : IntegerSeries) :
    exponentialSeriesProduct (exponentialSeriesProduct first second) third =
      exponentialSeriesProduct first (exponentialSeriesProduct second third) :=
  funext (fun n => exponential_product_associative_at n first second third)

theorem exponential_product_commutative_at (n : Nat) (first second : IntegerSeries) :
    exponentialSeriesProduct first second n = exponentialSeriesProduct second first n := by
  induction n generalizing first second with
  | zero => simp only [exponential_product_zero, Int.mul_comm]
  | succ n ih =>
    have left := congrArg (fun series : IntegerSeries => series n) (exponential_product_derivative first second)
    have right := congrArg (fun series : IntegerSeries => series n) (exponential_product_derivative second first)
    change exponentialSeriesProduct first second (n + 1) = _ at left
    change exponentialSeriesProduct second first (n + 1) = _ at right
    rw [left, right]
    change exponentialSeriesProduct (seriesDerivative first) second n +
      exponentialSeriesProduct first (seriesDerivative second) n = _
    rw [ih (seriesDerivative first) second, ih first (seriesDerivative second)]
    omega

theorem exponential_product_commutative (first second : IntegerSeries) :
    exponentialSeriesProduct first second = exponentialSeriesProduct second first :=
  funext (fun n => exponential_product_commutative_at n first second)

end ReducibleFlow.Formal

