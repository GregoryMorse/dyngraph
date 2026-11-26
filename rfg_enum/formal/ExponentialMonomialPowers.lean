module
public import ExponentialFactorials

@[expose] public section

/-! Ordinary powers in EGF coordinates, identified with the actual Bell
columns by monomial substitution and the proved composition product law. -/
namespace ReducibleFlow.Formal

def exponentialMonomial (degree : Nat) : IntegerSeries :=
  fun n => if n = degree then (Factorial degree : Int) else 0

def exponentialSeriesPower (content : IntegerSeries) : Nat → IntegerSeries
  | 0 => exponentialSeriesOne
  | k + 1 => exponentialSeriesProduct (exponentialSeriesPower content k) content

theorem exponential_monomial_zero : exponentialMonomial 0 = exponentialSeriesOne := rfl

theorem exponential_monomial_next (k : Nat) :
    exponentialMonomial (k + 1) = seriesShift (exponentialMonomial k) := by
  funext n
  cases n with
  | zero => simp [exponentialMonomial, seriesShift]
  | succ n =>
    by_cases same : n = k
    · subst n
      simp only [exponentialMonomial, seriesShift, ite_true, Factorial, Int.natCast_mul]
    · simp only [exponentialMonomial, seriesShift, Nat.add_right_cancel_iff,
        ite_eq_right same, Int.mul_zero]

theorem exponential_monomial_product (k : Nat) :
    exponentialMonomial (k + 1) = exponentialSeriesProduct seriesVariable (exponentialMonomial k) :=
  (exponential_monomial_next k).trans (exponential_variable_product _).symm

theorem exponential_power_as_monomial_composition (content : IntegerSeries) (zero : content 0 = 0)
    (k : Nat) :
    exponentialSeriesPower content k = exponentialSeriesCompose (exponentialMonomial k) content := by
  induction k with
  | zero => exact (exponential_compose_one content).symm
  | succ k ih =>
    rw [exponentialSeriesPower, ih, exponential_monomial_product, exponential_compose_product,
      exponential_compose_variable content zero]
    exact exponential_product_commutative _ _

theorem exponential_monomial_composition_column (content : IntegerSeries) (n k : Nat) :
    exponentialSeriesCompose (exponentialMonomial k) content n =
      (Factorial k : Int) * integerBellTable content n k := by
  rw [exponential_compose_as_prefix]
  have mask : IntPrefixSum (n + 1) (fun b => integerBellTable content n b * exponentialMonomial k b) =
      IntPrefixSum (n + 1) (fun b => if b = k then integerBellTable content n k * (Factorial k : Int) else 0) := by
    apply int_prefix_sum_congr
    intro b _
    by_cases same : b = k
    · subst b
      simp only [exponentialMonomial, ite_true]
    · simp only [exponentialMonomial, ite_eq_right same, Int.mul_zero]
  rw [mask]
  by_cases bounded : k ≤ n
  · rw [int_prefix_sum_single (n + 1) k (by omega), Int.mul_comm]
  · rw [integer_bell_above_size content n k (by omega), Int.zero_mul, Int.mul_zero]
    simp only [ite_self]
    exact sum_map_zero_integer _

theorem exponential_power_bell_column (content : IntegerSeries) (zero : content 0 = 0) (n k : Nat) :
    exponentialSeriesPower content k n = (Factorial k : Int) * integerBellTable content n k := by
  rw [exponential_power_as_monomial_composition content zero, exponential_monomial_composition_column]

end ReducibleFlow.Formal

