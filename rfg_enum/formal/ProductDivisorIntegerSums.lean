module
public import ProductDivisorReindexing

@[expose] public section

/-! Complete integer reindexing of the ORIGINAL variable-bound d/e
loops by product k and EVERY divisor d of k. Added rectangle cells are
proved zero before truncation; no bounded sample substitutes a theorem. -/
namespace ReducibleFlow.Formal

noncomputable def boundedPositiveProductPairListing (n : Nat) : FiniteListing (BoundedPositiveProductPair n) :=
  subtypeListing (productListing (finListing n) (finListing n)) _

noncomputable def boundedPositiveDivisorPairListing (n : Nat) : FiniteListing (BoundedPositiveDivisorPair n) :=
  subtypeListing (productListing (finListing n) (finListing n)) _

theorem positive_product_pair_whole_prefix (n : Nat) (weight : Nat → Nat → Int) :
    ((boundedPositiveProductPairListing n).elements.map (fun pair =>
      weight (pair.val.fst.val + 1) (pair.val.snd.val + 1))).sum =
      IntPrefixSum n (fun first => IntPrefixSum (n / (first + 1)) (fun second => weight (first + 1) (second + 1))) := by
  classical
  rw [boundedPositiveProductPairListing,
    weighted_subtype_sum_integer (productListing (finListing n) (finListing n))
      (fun pair : Fin n × Fin n => (pair.fst.val + 1) * (pair.snd.val + 1) ≤ n)
      (fun pair => weight (pair.fst.val + 1) (pair.snd.val + 1)), weighted_product_sum_integer]
  change IntPrefixSum n (fun first => IntPrefixSum n (fun second =>
    if (first + 1) * (second + 1) ≤ n then weight (first + 1) (second + 1) else 0)) = _
  apply int_prefix_sum_congr
  intro first _
  rw [int_prefix_sum_truncate _ (n / (first + 1)) n (Nat.div_le_self n (first + 1)) (by
    intro second after _
    have absent : ¬(first + 1) * (second + 1) ≤ n := by
      intro bounded
      rw [Nat.mul_comm] at bounded
      have quotient : second + 1 ≤ n / (first + 1) := (Nat.le_div_iff_mul_le (Nat.zero_lt_succ first)).mpr bounded
      omega
    exact ite_eq_right absent)]
  apply int_prefix_sum_congr
  intro second within
  have quotient : second + 1 ≤ n / (first + 1) := by omega
  have product := (Nat.le_div_iff_mul_le (Nat.zero_lt_succ first)).mp quotient
  rw [Nat.mul_comm] at product
  exact ite_eq_left product

theorem positive_divisor_pair_whole_prefix (n : Nat) (weight : Nat → Nat → Int) :
    ((boundedPositiveDivisorPairListing n).elements.map (fun pair =>
      weight (pair.val.snd.val + 1) ((pair.val.fst.val + 1) / (pair.val.snd.val + 1)))).sum =
      IntPrefixSum n (fun product => IntPrefixSum (product + 1) (fun divisor =>
        if divisor + 1 ∣ product + 1 then weight (divisor + 1) ((product + 1) / (divisor + 1)) else 0)) := by
  classical
  rw [boundedPositiveDivisorPairListing,
    weighted_subtype_sum_integer (productListing (finListing n) (finListing n))
      (fun pair : Fin n × Fin n => pair.snd.val + 1 ∣ pair.fst.val + 1)
      (fun pair => weight (pair.snd.val + 1) ((pair.fst.val + 1) / (pair.snd.val + 1))), weighted_product_sum_integer]
  change IntPrefixSum n (fun product => IntPrefixSum n (fun divisor =>
    if divisor + 1 ∣ product + 1 then weight (divisor + 1) ((product + 1) / (divisor + 1)) else 0)) = _
  apply int_prefix_sum_congr
  intro product within
  apply int_prefix_sum_truncate _ (product + 1) n (by omega)
  intro divisor after _
  have absent : ¬divisor + 1 ∣ product + 1 := by
    intro divides
    have bounded := Nat.le_of_dvd (Nat.zero_lt_succ product) divides
    omega
  exact ite_eq_right absent

theorem positive_product_divisor_whole_integer_reindex (n : Nat) (weight : Nat → Nat → Int) :
    IntPrefixSum n (fun first => IntPrefixSum (n / (first + 1)) (fun second => weight (first + 1) (second + 1))) =
      IntPrefixSum n (fun product => IntPrefixSum (product + 1) (fun divisor =>
        if divisor + 1 ∣ product + 1 then weight (divisor + 1) ((product + 1) / (divisor + 1)) else 0)) := by
  have moved := weighted_sum_relabel_integer (boundedPositiveProductPairListing n) (boundedPositiveDivisorPairListing n)
    (positiveProductDivisorLabels n)
    (fun pair => weight (pair.val.fst.val + 1) (pair.val.snd.val + 1))
    (fun pair => weight (pair.val.snd.val + 1) ((pair.val.fst.val + 1) / (pair.val.snd.val + 1))) (by
      intro pair
      change weight (pair.val.fst.val + 1) (pair.val.snd.val + 1) =
        weight (pair.val.fst.val + 1) (((positiveProductToDivisor n pair).val.fst.val + 1) /
          ((positiveProductToDivisor n pair).val.snd.val + 1))
      rw [positive_product_divisor_quotient_value])
  rw [positive_product_pair_whole_prefix, positive_divisor_pair_whole_prefix] at moved
  exact moved

theorem actual_mobius_whole_product_sum_cancellation (n : Nat) (positive : 0 < n) (value : Nat → Int) :
    IntPrefixSum n (fun first => IntPrefixSum (n / (first + 1))
      (fun second => mobiusSource (first + 1) * value ((first + 1) * (second + 1)))) = value 1 := by
  classical
  rw [positive_product_divisor_whole_integer_reindex n (fun d e => mobiusSource d * value (d * e))]
  have rows : ∀ product, product < n →
      IntPrefixSum (product + 1) (fun divisor => if divisor + 1 ∣ product + 1 then
        mobiusSource (divisor + 1) * value ((divisor + 1) * ((product + 1) / (divisor + 1))) else 0) =
      if product = 0 then value 1 else 0 := by
    intro product _
    have factor : IntPrefixSum (product + 1) (fun divisor => if divisor + 1 ∣ product + 1 then
        mobiusSource (divisor + 1) * value ((divisor + 1) * ((product + 1) / (divisor + 1))) else 0) =
      IntPrefixSum (product + 1) (fun divisor =>
        (if divisor + 1 ∣ product + 1 then mobiusSource (divisor + 1) else 0) * value (product + 1)) := by
      apply int_prefix_sum_congr
      intro divisor _
      by_cases divides : divisor + 1 ∣ product + 1
      · rw [ite_eq_left divides, ite_eq_left divides, Nat.mul_div_cancel' divides]
      · rw [ite_eq_right divides, ite_eq_right divides, Int.zero_mul]
    rw [factor, int_prefix_sum_mul_right, mobius_actual_complete_divisor_cancellation (product + 1) (Nat.zero_lt_succ product)]
    by_cases unit : product = 0
    · subst product
      rw [ite_eq_left rfl, ite_eq_left rfl, Int.one_mul]
    · rw [ite_eq_right unit, ite_eq_right (by omega), Int.zero_mul]
  have changed := int_prefix_sum_congr n _ _ rows
  exact changed.trans (int_prefix_sum_single n 0 positive (fun _ => value 1))

end ReducibleFlow.Formal

