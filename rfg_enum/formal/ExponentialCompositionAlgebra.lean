module
public import ExponentialProductAlgebra
public import FormalConeComposition

@[expose] public section

namespace ReducibleFlow.Formal

theorem exponential_compose_zero (outer inner : IntegerSeries) :
    exponentialSeriesCompose outer inner 0 = outer 0 := by
  simp [exponentialSeriesCompose, List.finRange_succ, List.finRange_zero, integerBellTable]

theorem exponential_compose_as_prefix (outer inner : IntegerSeries) (n : Nat) :
    exponentialSeriesCompose outer inner n =
      IntPrefixSum (n + 1) (fun k => integerBellTable inner n k * outer k) := rfl

theorem exponential_compose_add (first second inner : IntegerSeries) :
    exponentialSeriesCompose (fun n => first n + second n) inner =
      fun n => exponentialSeriesCompose first inner n + exponentialSeriesCompose second inner n := by
  funext n
  unfold exponentialSeriesCompose
  simp only [Int.mul_add, sum_map_add_integer]

theorem exponential_compose_truncate (outer inner : IntegerSeries) (m n : Nat) (bounded : m ≤ n) :
    IntPrefixSum (n + 1) (fun k => integerBellTable inner m k * outer k) =
      exponentialSeriesCompose outer inner m := by
  rw [exponential_compose_as_prefix]
  apply int_prefix_sum_truncate _ _ _ (by omega)
  intro k lower _
  rw [integer_bell_above_size inner m k (by omega), Int.zero_mul]

/-- Bell composition obeys the formal chain rule at every coefficient. -/
theorem exponential_compose_derivative (outer inner : IntegerSeries) :
    seriesDerivative (exponentialSeriesCompose outer inner) =
      exponentialSeriesProduct (seriesDerivative inner)
        (exponentialSeriesCompose (seriesDerivative outer) inner) := by
  funext n
  have head := int_prefix_sum_head (n + 1) (fun k => integerBellTable inner (n + 1) k * outer k)
  have initial : integerBellTable inner (n + 1) 0 = 0 := by rw [integerBellTable]
  rw [initial, Int.zero_mul, Int.zero_add] at head
  change exponentialSeriesCompose outer inner (n + 1) = _
  change exponentialSeriesCompose outer inner (n + 1) =
    IntPrefixSum (n + 1) (fun k => integerBellTable inner (n + 1) (k + 1) * outer (k + 1)) at head
  refine head.trans ?_
  have rows : IntPrefixSum (n + 1) (fun k => integerBellTable inner (n + 1) (k + 1) * outer (k + 1)) =
      IntPrefixSum (n + 1) (fun k => IntPrefixSum (n + 1) (fun i =>
        (Binomial n i : Int) * inner (i + 1) * integerBellTable inner (n - i) k * outer (k + 1))) := by
    apply int_prefix_sum_congr
    intro k _
    rw [integerBellTable]
    exact (sum_map_mul_right_integer _ (outer (k + 1)) _).symm
  refine rows.trans ((int_prefix_sum_exchange _ _ _).trans ?_)
  rw [exponential_product_as_prefix]
  apply int_prefix_sum_congr
  intro i _
  simp only [Int.mul_assoc]
  rw [int_prefix_sum_mul_left, int_prefix_sum_mul_left]
  have truncated := exponential_compose_truncate (seriesDerivative outer) inner (n - i) n (by omega)
  simpa only [Int.mul_assoc, seriesDerivative] using
    congrArg (fun value => (Binomial n i : Int) * inner (i + 1) * value) truncated

/-- Substitution preserves multiplication. The proof uses the verified
chain rule and Leibniz rule, with induction over finite coefficient prefixes. -/
theorem exponential_compose_product_at (n : Nat) (first second inner : IntegerSeries) :
    exponentialSeriesCompose (exponentialSeriesProduct first second) inner n =
      exponentialSeriesProduct (exponentialSeriesCompose first inner)
        (exponentialSeriesCompose second inner) n := by
  induction n using Nat.strongRecOn generalizing first second with
  | ind n ih =>
    cases n with
    | zero => simp only [exponential_compose_zero, exponential_product_zero]
    | succ n =>
      let firstImage := exponentialSeriesCompose first inner
      let secondImage := exponentialSeriesCompose second inner
      let firstSlope := exponentialSeriesCompose (seriesDerivative first) inner
      let secondSlope := exponentialSeriesCompose (seriesDerivative second) inner
      let slope := seriesDerivative inner
      have firstMatch : SeriesAgreeThrough n
          (exponentialSeriesCompose (exponentialSeriesProduct (seriesDerivative first) second) inner)
          (exponentialSeriesProduct firstSlope secondImage) := by
        intro m bound
        exact ih m (by omega) (seriesDerivative first) second
      have secondMatch : SeriesAgreeThrough n
          (exponentialSeriesCompose (exponentialSeriesProduct first (seriesDerivative second)) inner)
          (exponentialSeriesProduct firstImage secondSlope) := by
        intro m bound
        exact ih m (by omega) first (seriesDerivative second)
      have matched : SeriesAgreeThrough n
          (exponentialSeriesCompose (seriesDerivative (exponentialSeriesProduct first second)) inner)
          (fun m => exponentialSeriesProduct firstSlope secondImage m +
            exponentialSeriesProduct firstImage secondSlope m) := by
        rw [exponential_product_derivative, exponential_compose_add]
        intro m bound
        dsimp only
        rw [firstMatch m bound, secondMatch m bound]
      have left := congrArg (fun series : IntegerSeries => series n)
        (exponential_compose_derivative (exponentialSeriesProduct first second) inner)
      change exponentialSeriesCompose (exponentialSeriesProduct first second) inner (n + 1) = _ at left
      rw [left]
      rw [exponential_product_prefix_congr n slope _ slope _ (fun _ _ => rfl) matched,
        exponential_product_add_right]
      have right := congrArg (fun series : IntegerSeries => series n)
        (exponential_product_derivative firstImage secondImage)
      change exponentialSeriesProduct firstImage secondImage (n + 1) = _ at right
      change _ = exponentialSeriesProduct firstImage secondImage (n + 1)
      rw [right]
      have firstChain : seriesDerivative firstImage = exponentialSeriesProduct slope firstSlope :=
        exponential_compose_derivative first inner
      have secondChain : seriesDerivative secondImage = exponentialSeriesProduct slope secondSlope :=
        exponential_compose_derivative second inner
      rw [firstChain, secondChain, exponential_product_associative]
      have exchange : exponentialSeriesProduct firstImage (exponentialSeriesProduct slope secondSlope) =
          exponentialSeriesProduct slope (exponentialSeriesProduct firstImage secondSlope) := by
        rw [← exponential_product_associative, exponential_product_commutative firstImage slope,
          exponential_product_associative]
      rw [exchange]

theorem exponential_compose_product (first second inner : IntegerSeries) :
    exponentialSeriesCompose (exponentialSeriesProduct first second) inner =
      exponentialSeriesProduct (exponentialSeriesCompose first inner)
        (exponentialSeriesCompose second inner) :=
  funext (fun n => exponential_compose_product_at n first second inner)

end ReducibleFlow.Formal

