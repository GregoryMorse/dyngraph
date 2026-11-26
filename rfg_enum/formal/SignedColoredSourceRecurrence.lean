module
public import SignedColoredSourceSizeGrouping
public import SignedColoredPartitionArithmetic
public import IntegerRectangularMasks

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

open Classical

noncomputable def signedColoredSourceRecurrenceTerm (ordinary correction : Nat → Int)
    (n s ku km a b : Nat) : Int :=
  nonemptySourceSign (a + b) * (Binomial n s : Int) *
    SignedColoredPartitionNumber ordinary correction s a b *
      (2 ^ (s * (ku - a)) : Nat) *
        SignedColoredAcyclicInventoryNumber ordinary correction (n - s) (ku - a) (km - b)

theorem signed_colored_numeric_convolution_mask (ordinary correction : Nat → Int)
    (cap n s ku km : Nat) :
    (Binomial n s : Int) * signedColoredSourceNumericConvolution ordinary correction cap s (n - s) ku km =
      IntPrefixSum cap (fun a => IntPrefixSum cap (fun b =>
        if a ≤ ku ∧ b ≤ km then signedColoredSourceRecurrenceTerm ordinary correction n s ku km a b else 0)) := by
  unfold signedColoredSourceNumericConvolution
  rw [← int_prefix_sum_mul_left]
  apply int_prefix_sum_congr
  intro a _
  rw [← int_prefix_sum_mul_left]
  apply int_prefix_sum_congr
  intro b _
  unfold signedColoredSourceNumericRemainder signedColoredSourceRecurrenceTerm
  by_cases hit : a ≤ ku ∧ b ≤ km
  · rw [if_pos hit, if_pos hit]
    ac_rfl
  · rw [if_neg hit, if_neg hit, Int.mul_zero, Int.mul_zero, Int.mul_zero]

theorem signed_colored_source_recurrence_all_sizes (ordinary correction : Nat → Int)
    (n ku km : Nat) (positive : 0 < n) (firstBound : ku ≤ n) (secondBound : km ≤ n) :
    SignedColoredAcyclicInventoryNumber ordinary correction n ku km =
      IntPrefixSum (ku + 1) (fun a => IntPrefixSum (km + 1) (fun b =>
        IntPrefixSum (n + 1) (fun s => signedColoredSourceRecurrenceTerm ordinary correction n s ku km a b))) := by
  rw [signed_colored_source_numeric_size_sum ordinary correction n ku km positive firstBound secondBound]
  have expanded := int_prefix_sum_congr (n + 1) _ _ (fun s _ =>
    signed_colored_numeric_convolution_mask ordinary correction (n + 1) n s ku km)
  refine expanded.trans ?_
  rw [int_prefix_sum_exchange]
  have rows := int_prefix_sum_congr (n + 1) _ _ (fun a _ =>
    int_prefix_sum_exchange (n + 1) (n + 1) (fun s b =>
      if a ≤ ku ∧ b ≤ km then signedColoredSourceRecurrenceTerm ordinary correction n s ku km a b else 0))
  refine rows.trans ?_
  have masks (a b : Nat) :
      IntPrefixSum (n + 1) (fun s =>
        if a ≤ ku ∧ b ≤ km then signedColoredSourceRecurrenceTerm ordinary correction n s ku km a b else 0) =
        if a ≤ ku ∧ b ≤ km then
          IntPrefixSum (n + 1) (fun s => signedColoredSourceRecurrenceTerm ordinary correction n s ku km a b) else 0 := by
    by_cases hit : a ≤ ku ∧ b ≤ km
    · simp only [if_pos hit]
    · simp only [if_neg hit]
      exact sum_map_zero_integer _
  have masked := int_prefix_sum_congr (n + 1) _ _ (fun a _ =>
    int_prefix_sum_congr (n + 1) _ _ (fun b _ => masks a b))
  exact masked.trans (int_prefix_rectangular_mask (n + 1) ku km (by omega) (by omega)
    (fun a b => IntPrefixSum (n + 1) (fun s => signedColoredSourceRecurrenceTerm ordinary correction n s ku km a b)))

theorem signed_colored_source_zero_size_term (ordinary correction : Nat → Int) (n ku km a b : Nat) :
    signedColoredSourceRecurrenceTerm ordinary correction n 0 ku km a b = 0 := by
  unfold signedColoredSourceRecurrenceTerm
  by_cases empty : a = 0 ∧ b = 0
  · rw [empty.1, empty.2]
    have sign : nonemptySourceSign (0 + 0) = 0 := if_pos rfl
    rw [sign, Int.zero_mul, Int.zero_mul, Int.zero_mul, Int.zero_mul]
  · rw [signed_colored_partition_number_zero, if_neg empty, Int.mul_zero, Int.zero_mul, Int.zero_mul]

theorem signed_colored_source_no_source_term (ordinary correction : Nat → Int) (n s ku km : Nat) :
    signedColoredSourceRecurrenceTerm ordinary correction n s ku km 0 0 = 0 := by
  unfold signedColoredSourceRecurrenceTerm
  have sign : nonemptySourceSign (0 + 0) = 0 := if_pos rfl
  rw [sign, Int.zero_mul, Int.zero_mul, Int.zero_mul, Int.zero_mul]

theorem signed_colored_source_too_many_blocks_term (ordinary correction : Nat → Int)
    (n s ku km a b : Nat) (large : s < a + b) :
    signedColoredSourceRecurrenceTerm ordinary correction n s ku km a b = 0 := by
  unfold signedColoredSourceRecurrenceTerm
  rw [signed_colored_partition_number_above_bound ordinary correction s a b large,
    Int.mul_zero, Int.zero_mul, Int.zero_mul]

theorem signed_colored_acyclic_inventory_number_recurrence (ordinary correction : Nat → Int)
    (n ku km : Nat) (firstBound : ku ≤ n + 1) (secondBound : km ≤ n + 1) :
    SignedColoredAcyclicInventoryNumber ordinary correction (n + 1) ku km =
      IntPrefixSum (ku + 1) (fun a => IntPrefixSum (km + 1) (fun b => IntPrefixSum (n + 1) (fun i =>
        nonemptySourceSign (a + b) * (Binomial (n + 1) (i + 1) : Int) *
          SignedColoredPartitionNumber ordinary correction (i + 1) a b *
            (2 ^ ((i + 1) * (ku - a)) : Nat) *
              SignedColoredAcyclicInventoryNumber ordinary correction (n - i) (ku - a) (km - b)))) := by
  rw [signed_colored_source_recurrence_all_sizes ordinary correction (n + 1) ku km (by omega) firstBound secondBound]
  apply int_prefix_sum_congr
  intro a _
  apply int_prefix_sum_congr
  intro b _
  rw [int_prefix_sum_head, signed_colored_source_zero_size_term, Int.zero_add]
  apply int_prefix_sum_congr
  intro i _
  unfold signedColoredSourceRecurrenceTerm
  have remaining : n + 1 - (i + 1) = n - i := by omega
  rw [remaining]

end ReducibleFlow.Formal

