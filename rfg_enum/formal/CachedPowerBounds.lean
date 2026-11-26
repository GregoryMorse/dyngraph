module
public import CachedOperandBounds

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u

abbrev CachedPowerBounded {Address : Type u} (expression : CachedIntExpr Address)
    (values : Address → Int) (scale exponent : Nat) :=
  CachedOperandsBounded expression values (2 ^ (exponent * scale))

theorem cached_power_bound_mono {Address : Type u} (expression : CachedIntExpr Address)
    (values : Address → Int) (scale first second : Nat)
    (bounded : CachedPowerBounded expression values scale first) (larger : first ≤ second) :
    CachedPowerBounded expression values scale second :=
  cached_operands_bound_mono expression values _ _ bounded
    (Nat.pow_le_pow_of_le (by omega) (Nat.mul_le_mul_right scale larger))

theorem cached_power_mul_bound {Address : Type u} (values : Address → Int)
    (first second : CachedIntExpr Address) (scale firstExponent secondExponent : Nat)
    (firstBound : CachedPowerBounded first values scale firstExponent)
    (secondBound : CachedPowerBounded second values scale secondExponent) :
    CachedPowerBounded (.mul first second) values scale (firstExponent + secondExponent) := by
  have product := cached_mul_operand_bound values first second _ _ firstBound secondBound
    Nat.one_le_two_pow Nat.one_le_two_pow
  simpa only [CachedPowerBounded, Nat.add_mul, Nat.pow_add] using product

theorem power_double_scale_bound (scale exponent : Nat) (positive : 1 ≤ scale) :
    2 ^ (exponent * scale) + 2 ^ (exponent * scale) ≤ 2 ^ ((exponent + 1) * scale) := by
  have multiplier : 2 ≤ 2 ^ scale := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_of_le (by omega) positive
  have product := Nat.mul_le_mul_right (2 ^ (exponent * scale)) multiplier
  have identity : (2 ^ scale) * (2 ^ (exponent * scale)) = 2 ^ ((exponent + 1) * scale) := by
    rw [← Nat.pow_add, Nat.add_mul, Nat.one_mul]
    exact congrArg (fun n => 2 ^ n) (Nat.add_comm _ _)
  rw [identity] at product
  omega

theorem cached_power_add_bound {Address : Type u} (values : Address → Int)
    (first second : CachedIntExpr Address) (scale exponent : Nat) (positive : 1 ≤ scale)
    (firstBound : CachedPowerBounded first values scale exponent)
    (secondBound : CachedPowerBounded second values scale exponent) :
    CachedPowerBounded (.add first second) values scale (exponent + 1) :=
  cached_operands_bound_mono _ values _ _
    (cached_add_operand_bound values first second _ _ firstBound secondBound)
    (power_double_scale_bound scale exponent positive)

theorem cached_power_sub_bound {Address : Type u} (values : Address → Int)
    (first second : CachedIntExpr Address) (scale exponent : Nat) (positive : 1 ≤ scale)
    (firstBound : CachedPowerBounded first values scale exponent)
    (secondBound : CachedPowerBounded second values scale exponent) :
    CachedPowerBounded (.sub first second) values scale (exponent + 1) :=
  cached_operands_bound_mono _ values _ _
    (cached_sub_operand_bound values first second _ _ firstBound secondBound)
    (power_double_scale_bound scale exponent positive)

theorem cached_power_prefix_bound {Address : Type u} (values : Address → Int)
    (n : Nat) (term : Nat → CachedIntExpr Address) (scale exponent : Nat)
    (sizeBound : n ≤ 2 ^ scale)
    (bounded : ∀ i, i < n → CachedPowerBounded (term i) values scale exponent) :
    CachedPowerBounded (cachedPrefixSum n term) values scale (exponent + 1) := by
  have sum := cached_prefix_sum_operand_bound values n term (2 ^ (exponent * scale)) bounded
  have scaled := Nat.mul_le_mul_right (2 ^ (exponent * scale)) sizeBound
  have identity : (2 ^ scale) * (2 ^ (exponent * scale)) = 2 ^ ((exponent + 1) * scale) := by
    rw [← Nat.pow_add, Nat.add_mul, Nat.one_mul]
    exact congrArg (fun n => 2 ^ n) (Nat.add_comm _ _)
  rw [identity] at scaled
  exact cached_operands_bound_mono _ values _ _ sum scaled

end ReducibleFlow.Formal

