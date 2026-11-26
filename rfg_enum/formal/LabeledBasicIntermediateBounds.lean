module
public import LabeledOperandScales

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem labeled_strong_intermediate_bound (bound n : Nat) (nBound : n ≤ bound) :
    CachedPowerBounded (labeledStrongExpression n) labeledTableValue (labeledOperandScale bound) 32 := by
  cases n with
  | zero => exact labeled_zero_literal_power_bound bound 32
  | succ n =>
    cases n with
    | zero => exact labeled_one_literal_power_bound bound 32
    | succ n =>
      rw [labeledStrongExpression]
      apply cached_power_prefix_bound _ _ _ _ 31 (labeled_prefix_power_size bound _ (by omega))
      intro m mBound
      apply cached_power_mul_bound _ _ _ _ 20 11
      · apply cached_power_mul_bound _ _ _ _ 10 10
        · exact labeled_read_power_bound _ _ ⟨by omega, by omega⟩
        · apply labeled_read_power_bound
          change n + 1 - m ≤ bound * bound
          have square : bound ≤ bound * bound := by
            simpa only [Nat.mul_one] using Nat.mul_le_mul_left bound (show 1 ≤ bound by omega)
          omega
      · apply cached_power_prefix_bound _ _ _ _ 10 (labeled_prefix_power_size bound _ (by omega))
        intro k kBound
        apply labeled_read_power_bound
        change 1 ≤ bound ∧ n + 1 - m + m ≤ bound ∧ k ≤ bound
        omega

theorem labeled_block_intermediate_bound (bound n k : Nat) (nBound : n ≤ bound) (kBound : k ≤ bound) :
    CachedPowerBounded (labeledBlockExpression n k) labeledTableValue (labeledOperandScale bound) 41 := by
  cases n with
  | zero => exact labeled_indicator_literal_power_bound bound 41 (k = 0)
  | succ n =>
    cases k with
    | zero => exact labeled_zero_literal_power_bound bound 41
    | succ k =>
      rw [labeledBlockExpression]
      apply cached_power_prefix_bound _ _ _ _ 40 (labeled_prefix_power_size bound _ (by omega))
      intro i iBound
      apply cached_power_mul_bound _ _ _ _ 30 10
      · apply cached_power_mul_bound _ _ _ _ 20 10
        · apply cached_power_mul_bound _ _ _ _ 10 10
          · exact labeled_read_power_bound _ _ ⟨by omega, by omega⟩
          · apply labeled_small_literal_power_bound
            rw [← Int.natCast_one, ← Int.natCast_add, Int.natAbs_natCast]
            omega
        · exact labeled_read_power_bound _ _ (by change i + 1 ≤ bound; omega)
      · exact labeled_read_power_bound _ _ ⟨by omega, by omega⟩

theorem labeled_acyclic_intermediate_bound (bound n k : Nat) (nBound : n ≤ bound) (kBound : k ≤ bound) :
    CachedPowerBounded (labeledAcyclicExpression n k) labeledTableValue (labeledOperandScale bound) 52 := by
  by_cases zero : k = 0
  · rw [labeledAcyclicExpression, if_pos zero]
    exact labeled_indicator_literal_power_bound bound 52 (n = 0)
  · by_cases bounded : k ≤ n
    · rw [labeledAcyclicExpression, if_neg zero, if_pos bounded]
      apply cached_power_prefix_bound _ _ _ _ 51 (labeled_prefix_power_size bound _ (by omega))
      intro j jBound
      apply cached_power_mul_bound _ _ _ _ 10 41
      · apply labeled_small_literal_power_bound
        rw [alternating_sign_nat_abs]
        omega
      · apply cached_power_prefix_bound _ _ _ _ 40 (labeled_prefix_power_size bound _ (by omega))
        intro i iBound
        apply cached_power_mul_bound _ _ _ _ 30 10
        · apply cached_power_mul_bound _ _ _ _ 20 10
          · apply cached_power_mul_bound _ _ _ _ 10 10
            · exact labeled_read_power_bound _ _ ⟨nBound, by omega⟩
            · exact labeled_read_power_bound _ _ ⟨by omega, by omega⟩
          · apply labeled_read_power_bound
            exact Nat.mul_le_mul (by omega) (by omega)
        · exact labeled_read_power_bound _ _ ⟨by omega, by omega⟩
    · rw [labeledAcyclicExpression, if_neg zero, if_neg bounded]
      exact labeled_zero_literal_power_bound bound 52

end ReducibleFlow.Formal

