module
public import LabeledBasicIntermediateBounds

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem labeled_reachable_intermediate_bound (bound a n k : Nat)
    (aBound : a ≤ bound) (nBound : n ≤ bound) (kBound : k ≤ bound) :
    CachedPowerBounded (labeledReachableExpression a n k) labeledTableValue (labeledOperandScale bound) 43 := by
  by_cases zero : k = 0
  · rw [labeledReachableExpression, if_pos zero]
    exact labeled_indicator_literal_power_bound bound 43 (n = 0)
  · rw [labeledReachableExpression, if_neg zero]
    apply cached_power_sub_bound _ _ _ _ 42 (labeled_operand_scale_positive bound)
    · apply cached_power_bound_mono _ _ _ 20 42 _ (by omega)
      apply cached_power_mul_bound _ _ _ _ 10 10
      · exact labeled_read_power_bound _ _ (Nat.mul_le_mul aBound kBound)
      · exact labeled_read_power_bound _ _ ⟨nBound, kBound⟩
    · apply cached_power_prefix_bound _ _ _ _ 41 (labeled_prefix_power_size bound _ (by omega))
      intro m mBound
      apply cached_power_prefix_bound _ _ _ _ 40 (labeled_prefix_power_size bound _ (by omega))
      intro s sBound
      apply cached_power_mul_bound _ _ _ _ 30 10
      · apply cached_power_mul_bound _ _ _ _ 20 10
        · apply cached_power_mul_bound _ _ _ _ 10 10
          · exact labeled_read_power_bound _ _ ⟨nBound, by omega⟩
          · exact labeled_read_power_bound _ _ ⟨aBound, by omega, by omega⟩
        · exact labeled_read_power_bound _ _ (Nat.mul_le_mul (by omega) (by omega))
      · exact labeled_read_power_bound _ _ ⟨by omega, by omega⟩

theorem labeled_marked_intermediate_bound (bound unmarked marked k : Nat)
    (massBound : unmarked + marked ≤ bound) (kBound : k ≤ bound) :
    CachedPowerBounded (labeledMarkedExpression unmarked marked k) labeledTableValue (labeledOperandScale bound) 41 := by
  rw [labeledMarkedExpression]
  apply cached_power_prefix_bound _ _ _ _ 40 (labeled_prefix_power_size bound _ (by omega))
  intro m mBound
  apply cached_power_mul_bound _ _ _ _ 30 10
  · apply cached_power_mul_bound _ _ _ _ 20 10
    · apply cached_power_mul_bound _ _ _ _ 10 10
      · apply labeled_small_literal_power_bound
        rw [alternating_sign_nat_abs]
        omega
      · exact labeled_read_power_bound _ _ ⟨by omega, by omega⟩
    · exact labeled_read_power_bound _ _ ⟨by omega, by omega⟩
  · exact labeled_read_power_bound _ _ (Nat.mul_le_mul (by omega) (by omega))

theorem labeled_marked_reachable_intermediate_bound (bound a unmarked marked k : Nat)
    (aBound : a ≤ bound) (massBound : unmarked + marked ≤ bound) (kBound : k ≤ bound) :
    CachedPowerBounded (labeledMarkedReachableExpression a unmarked marked k)
      labeledTableValue (labeledOperandScale bound) 54 := by
  by_cases zero : k = 0
  · rw [labeledMarkedReachableExpression, if_pos zero]
    exact labeled_indicator_literal_power_bound bound 54 (unmarked = 0 ∧ marked = 0)
  · rw [labeledMarkedReachableExpression, if_neg zero]
    apply cached_power_sub_bound _ _ _ _ 53 (labeled_operand_scale_positive bound)
    · apply cached_power_bound_mono _ _ _ 20 53 _ (by omega)
      apply cached_power_mul_bound _ _ _ _ 10 10
      · exact labeled_read_power_bound _ _ (Nat.mul_le_mul aBound kBound)
      · exact labeled_read_power_bound _ _ ⟨massBound, kBound⟩
    · apply cached_power_prefix_bound _ _ _ _ 52 (labeled_prefix_power_size bound _ (by omega))
      intro m mBound
      apply cached_power_prefix_bound _ _ _ _ 51 (labeled_prefix_power_size bound _ (by omega))
      intro i iBound
      apply cached_power_prefix_bound _ _ _ _ 50 (labeled_prefix_power_size bound _ (by omega))
      intro j jBound
      apply cached_power_mul_bound _ _ _ _ 40 10
      · apply cached_power_mul_bound _ _ _ _ 30 10
        · apply cached_power_mul_bound _ _ _ _ 20 10
          · apply cached_power_mul_bound _ _ _ _ 10 10
            · exact labeled_read_power_bound _ _ ⟨by omega, by omega⟩
            · exact labeled_read_power_bound _ _ ⟨by omega, by omega⟩
          · apply labeled_read_power_bound
            change a ≤ bound ∧ i + j ≤ bound ∧ m ≤ bound
            omega
        · exact labeled_read_power_bound _ _ (Nat.mul_le_mul (by omega) (by omega))
      · apply labeled_read_power_bound
        change unmarked - i + (marked - j) ≤ bound ∧ k - m ≤ bound
        omega

end ReducibleFlow.Formal

