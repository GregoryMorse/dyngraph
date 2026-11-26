module
public import ExponentialCompositionAlgebra

@[expose] public section

namespace ReducibleFlow.Formal

theorem exponential_exp_derivative (content : IntegerSeries) :
    seriesDerivative (exponentialSeriesExp content) =
      exponentialSeriesProduct (seriesDerivative content) (exponentialSeriesExp content) :=
  funext (fun n => exponential_series_exp_recurrence content n)

theorem exponential_exp_compose_at (n : Nat) (outer inner : IntegerSeries) :
    exponentialSeriesCompose (exponentialSeriesExp outer) inner n =
      exponentialSeriesExp (exponentialSeriesCompose outer inner) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [exponential_compose_zero, exponential_series_exp_zero, exponential_series_exp_zero]
    | succ n =>
      have left := congrArg (fun series : IntegerSeries => series n)
        (exponential_compose_derivative (exponentialSeriesExp outer) inner)
      change exponentialSeriesCompose (exponentialSeriesExp outer) inner (n + 1) = _ at left
      rw [exponential_exp_derivative, exponential_compose_product,
        ← exponential_product_associative, ← exponential_compose_derivative] at left
      rw [left, exponential_series_exp_recurrence]
      change exponentialSeriesProduct (seriesDerivative (exponentialSeriesCompose outer inner))
        (exponentialSeriesCompose (exponentialSeriesExp outer) inner) n =
        exponentialSeriesProduct (seriesDerivative (exponentialSeriesCompose outer inner))
          (exponentialSeriesExp (exponentialSeriesCompose outer inner)) n
      exact exponential_product_prefix_congr n _ _ _ _ (fun _ _ => rfl)
        (fun m bound => ih m (by omega))

theorem exponential_exp_compose (outer inner : IntegerSeries) :
    exponentialSeriesCompose (exponentialSeriesExp outer) inner =
      exponentialSeriesExp (exponentialSeriesCompose outer inner) :=
  funext (fun n => exponential_exp_compose_at n outer inner)

theorem exponential_compose_scale (factor : Int) (outer inner : IntegerSeries) :
    exponentialSeriesCompose (fun n => factor * outer n) inner =
      fun n => factor * exponentialSeriesCompose outer inner n := by
  funext n
  unfold exponentialSeriesCompose
  have changed : ((List.finRange (n + 1)).map (fun k =>
      integerBellTable inner n k.val * (factor * outer k.val))).sum =
    ((List.finRange (n + 1)).map (fun k =>
      factor * (integerBellTable inner n k.val * outer k.val))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro k _
    simp only [Int.mul_left_comm]
  exact changed.trans (sum_map_mul_left_integer _ _ _)

theorem exponential_compose_neg (outer inner : IntegerSeries) :
    exponentialSeriesCompose (fun n => -outer n) inner =
      fun n => -exponentialSeriesCompose outer inner n := by
  funext n
  unfold exponentialSeriesCompose
  simp only [Int.mul_neg, sum_map_neg_integer]

theorem exponential_compose_subtract (first second inner : IntegerSeries) :
    exponentialSeriesCompose (fun n => first n - second n) inner =
      fun n => exponentialSeriesCompose first inner n - exponentialSeriesCompose second inner n := by
  simp only [Int.sub_eq_add_neg, exponential_compose_add, exponential_compose_neg]

theorem integer_bell_zero_column (inner : IntegerSeries) (n : Nat) :
    integerBellTable inner n 0 = exponentialSeriesOne n := by
  cases n <;> rw [integerBellTable] <;> simp [exponentialSeriesOne]

theorem exponential_compose_one (inner : IntegerSeries) :
    exponentialSeriesCompose exponentialSeriesOne inner = exponentialSeriesOne := by
  funext n
  rw [exponential_compose_as_prefix]
  have mask : IntPrefixSum (n + 1) (fun k => integerBellTable inner n k * exponentialSeriesOne k) =
      IntPrefixSum (n + 1) (fun k => if k = 0 then integerBellTable inner n k else 0) := by
    apply int_prefix_sum_congr
    intro k _
    by_cases zero : k = 0 <;> simp [exponentialSeriesOne, zero]
  rw [mask, int_prefix_sum_single (n + 1) 0 (by omega), integer_bell_zero_column]

theorem binomial_diagonal (n : Nat) : Binomial n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Binomial, ih, binomial_above n (n + 1) (by omega), Nat.add_zero]

theorem integer_bell_one_column (inner : IntegerSeries) (n : Nat) :
    integerBellTable inner (n + 1) 1 = inner (n + 1) := by
  rw [integerBellTable]
  change IntPrefixSum (n + 1) (fun i =>
    (Binomial n i : Int) * inner (i + 1) * integerBellTable inner (n - i) 0) = _
  have mask : IntPrefixSum (n + 1) (fun i =>
      (Binomial n i : Int) * inner (i + 1) * integerBellTable inner (n - i) 0) =
      IntPrefixSum (n + 1) (fun i => if i = n then inner (n + 1) else 0) := by
    apply int_prefix_sum_congr
    intro i bound
    rw [integer_bell_zero_column]
    by_cases same : i = n
    · subst i
      simp [exponentialSeriesOne, binomial_diagonal]
    · have notZero : n - i ≠ 0 := by omega
      simp only [exponentialSeriesOne, if_neg notZero, Int.mul_zero, if_neg same]
  rw [mask, int_prefix_sum_single (n + 1) n (by omega)]

def seriesVariable : IntegerSeries := fun n => if n = 1 then 1 else 0
def seriesShift (series : IntegerSeries) : IntegerSeries
  | 0 => 0
  | n + 1 => (n + 1 : Nat) * series n

theorem exponential_compose_variable (inner : IntegerSeries) (zero : inner 0 = 0) :
    exponentialSeriesCompose seriesVariable inner = inner := by
  funext n
  cases n with
  | zero => rw [exponential_compose_zero, zero]; rfl
  | succ n =>
    rw [exponential_compose_as_prefix]
    have mask : IntPrefixSum (n + 1 + 1) (fun k => integerBellTable inner (n + 1) k * seriesVariable k) =
        IntPrefixSum (n + 1 + 1) (fun k => if k = 1 then integerBellTable inner (n + 1) k else 0) := by
      apply int_prefix_sum_congr
      intro k _
      by_cases one : k = 1 <;> simp [seriesVariable, one]
    rw [mask, int_prefix_sum_single (n + 1 + 1) 1 (by omega), integer_bell_one_column]

theorem exponential_variable_product (series : IntegerSeries) :
    exponentialSeriesProduct seriesVariable series = seriesShift series := by
  funext n
  cases n with
  | zero => rw [exponential_product_zero]; simp [seriesVariable, seriesShift]
  | succ n =>
    rw [exponential_product_as_prefix]
    have mask : IntPrefixSum (n + 1 + 1) (fun i =>
        (Binomial (n + 1) i : Int) * seriesVariable i * series (n + 1 - i)) =
      IntPrefixSum (n + 1 + 1) (fun i => if i = 1 then
        (Binomial (n + 1) i : Int) * series (n + 1 - i) else 0) := by
      apply int_prefix_sum_congr
      intro i _
      by_cases one : i = 1 <;> simp [seriesVariable, one]
    rw [mask, int_prefix_sum_single (n + 1 + 1) 1 (by omega), binomial_one_column]
    simp only [Nat.add_sub_cancel, seriesShift]

theorem exponential_compose_shift (outer inner : IntegerSeries) (zero : inner 0 = 0) :
    exponentialSeriesCompose (seriesShift outer) inner =
      exponentialSeriesProduct inner (exponentialSeriesCompose outer inner) := by
  rw [← exponential_variable_product, exponential_compose_product, exponential_compose_variable inner zero]

end ReducibleFlow.Formal

