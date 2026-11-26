module
public import MobiusDivisorCancellation
public import WeightedIntegerPiSums

@[expose] public section

/-! Both exact inverse maps between EVERY bounded positive product pair
and EVERY original product/divisor pair. No pair or divisor is omitted. -/
namespace ReducibleFlow.Formal

abbrev BoundedPositiveProductPair (n : Nat) :=
  {pair : Fin n × Fin n // (pair.fst.val + 1) * (pair.snd.val + 1) ≤ n}

abbrev BoundedPositiveDivisorPair (n : Nat) :=
  {pair : Fin n × Fin n // pair.snd.val + 1 ∣ pair.fst.val + 1}

def positiveProductToDivisor (n : Nat) (pair : BoundedPositiveProductPair n) : BoundedPositiveDivisorPair n := by
  let product := (pair.val.fst.val + 1) * (pair.val.snd.val + 1)
  have positive : 0 < product := Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  have bounded : product ≤ n := pair.property
  refine ⟨(⟨product - 1, by omega⟩, pair.val.fst), ?_⟩
  change pair.val.fst.val + 1 ∣ product - 1 + 1
  rw [Nat.sub_add_cancel (by omega)]
  exact Nat.dvd_mul_right _ _

def positiveDivisorToProduct (n : Nat) (pair : BoundedPositiveDivisorPair n) : BoundedPositiveProductPair n := by
  let product := pair.val.fst.val + 1
  let divisor := pair.val.snd.val + 1
  have divides : divisor ∣ product := pair.property
  have positive : 0 < product / divisor := mobius_trial_division_positive product divisor (Nat.zero_lt_succ _) divides
  have quotientBound : product / divisor ≤ n := Nat.le_trans (Nat.div_le_self product divisor) (by have bounded := pair.val.fst.isLt; omega)
  refine ⟨(pair.val.snd, ⟨product / divisor - 1, by omega⟩), ?_⟩
  change divisor * (product / divisor - 1 + 1) ≤ n
  rw [Nat.sub_add_cancel (by omega), Nat.mul_div_cancel' divides]
  have bounded := pair.val.fst.isLt
  omega

theorem positive_product_divisor_product_roundtrip (n : Nat) (pair : BoundedPositiveProductPair n) :
    positiveDivisorToProduct n (positiveProductToDivisor n pair) = pair := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Fin.ext
    have positive : 0 < (pair.val.fst.val + 1) * (pair.val.snd.val + 1) :=
      Nat.mul_pos (Nat.zero_lt_succ pair.val.fst.val) (Nat.zero_lt_succ pair.val.snd.val)
    change (((pair.val.fst.val + 1) * (pair.val.snd.val + 1) - 1 + 1) / (pair.val.fst.val + 1) - 1) = pair.val.snd.val
    rw [Nat.sub_add_cancel (by omega), Nat.mul_div_cancel_left _ (Nat.zero_lt_succ _)]
    omega

theorem positive_divisor_product_divisor_roundtrip (n : Nat) (pair : BoundedPositiveDivisorPair n) :
    positiveProductToDivisor n (positiveDivisorToProduct n pair) = pair := by
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    have positive := mobius_trial_division_positive (pair.val.fst.val + 1) (pair.val.snd.val + 1)
      (Nat.zero_lt_succ _) pair.property
    change ((pair.val.snd.val + 1) * ((pair.val.fst.val + 1) / (pair.val.snd.val + 1) - 1 + 1) - 1) = pair.val.fst.val
    rw [Nat.sub_add_cancel (by omega), Nat.mul_div_cancel' pair.property]
    omega
  · rfl

def positiveProductDivisorLabels (n : Nat) : LabelIso (BoundedPositiveProductPair n) (BoundedPositiveDivisorPair n) where
  forward := positiveProductToDivisor n
  backward := positiveDivisorToProduct n
  left_inverse := positive_product_divisor_product_roundtrip n
  right_inverse := positive_divisor_product_divisor_roundtrip n

theorem positive_product_divisor_first_value (n : Nat) (pair : BoundedPositiveProductPair n) :
    (positiveProductToDivisor n pair).val.fst.val + 1 = (pair.val.fst.val + 1) * (pair.val.snd.val + 1) := by
  have positive : 0 < (pair.val.fst.val + 1) * (pair.val.snd.val + 1) :=
      Nat.mul_pos (Nat.zero_lt_succ pair.val.fst.val) (Nat.zero_lt_succ pair.val.snd.val)
  change (pair.val.fst.val + 1) * (pair.val.snd.val + 1) - 1 + 1 = _
  omega

theorem positive_product_divisor_quotient_value (n : Nat) (pair : BoundedPositiveProductPair n) :
    ((positiveProductToDivisor n pair).val.fst.val + 1) /
      ((positiveProductToDivisor n pair).val.snd.val + 1) = pair.val.snd.val + 1 := by
  rw [positive_product_divisor_first_value]
  change (pair.val.fst.val + 1) * (pair.val.snd.val + 1) / (pair.val.fst.val + 1) = _
  exact Nat.mul_div_cancel_left _ (Nat.zero_lt_succ _)

end ReducibleFlow.Formal

