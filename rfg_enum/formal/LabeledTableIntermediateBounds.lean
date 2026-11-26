module
public import LabeledReachableIntermediateBounds

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem labeled_source_intermediate_bound (bound n : Nat) (nBound : n ≤ bound) :
    CachedPowerBounded (labeledSourceExpression n) labeledTableValue (labeledOperandScale bound) 11 := by
  cases n with
  | zero => exact labeled_zero_literal_power_bound bound 11
  | succ n =>
    rw [labeledSourceExpression]
    apply cached_power_prefix_bound _ _ _ _ 10 (labeled_prefix_power_size bound _ (by omega))
    intro k kBound
    apply labeled_read_power_bound
    change 1 ≤ bound ∧ n ≤ bound ∧ k ≤ bound
    omega

theorem labeled_rooted_intermediate_bound (bound n : Nat) (nBound : n ≤ bound) :
    CachedPowerBounded (labeledRootedExpression n) labeledTableValue (labeledOperandScale bound) 20 := by
  cases n with
  | zero => exact labeled_zero_literal_power_bound bound 20
  | succ n =>
    rw [labeledRootedExpression]
    apply cached_power_mul_bound _ _ _ _ 10 10
    · apply labeled_read_power_bound
      change n ≤ bound * bound
      have square : bound ≤ bound * bound := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left bound (show 1 ≤ bound by omega)
      omega
    · exact labeled_read_power_bound _ _ nBound

theorem labeled_table_expression_intermediate_bound (bound : Nat) (address : LabeledTableAddress)
    (bounded : LabeledTableWithin bound address) :
    CachedPowerBounded (labeledTableExpression address) labeledTableValue (labeledOperandScale bound) 60 := by
  cases address with
  | binomial n k =>
    cases n with
    | zero => exact labeled_indicator_literal_power_bound bound 60 (k = 0)
    | succ n =>
      cases k with
      | zero => exact labeled_one_literal_power_bound bound 60
      | succ k =>
        have limits : n + 1 ≤ bound ∧ k + 1 ≤ bound := bounded
        apply cached_power_bound_mono _ _ _ 11 60 _ (by omega)
        apply cached_power_add_bound _ _ _ _ 10 (labeled_operand_scale_positive bound)
        · exact labeled_read_power_bound _ _ ⟨by omega, by omega⟩
        · exact labeled_read_power_bound _ _ ⟨by omega, by omega⟩
  | dyadic exponent =>
    cases exponent with
    | zero => exact labeled_one_literal_power_bound bound 60
    | succ exponent =>
      apply cached_power_bound_mono _ _ _ 11 60 _ (by omega)
      apply cached_power_add_bound _ _ _ _ 10 (labeled_operand_scale_positive bound)
      all_goals
        apply labeled_read_power_bound
        change exponent ≤ bound * bound
        have limit : exponent + 1 ≤ bound * bound := bounded
        omega
  | strong n => exact cached_power_bound_mono _ _ _ 32 60 (labeled_strong_intermediate_bound bound n bounded) (by omega)
  | blocks n k =>
    exact cached_power_bound_mono _ _ _ 41 60
      (labeled_block_intermediate_bound bound n k bounded.1 bounded.2) (by omega)
  | acyclic n k =>
    exact cached_power_bound_mono _ _ _ 52 60
      (labeled_acyclic_intermediate_bound bound n k bounded.1 bounded.2) (by omega)
  | reachable a n k =>
    exact cached_power_bound_mono _ _ _ 43 60
      (labeled_reachable_intermediate_bound bound a n k bounded.1 bounded.2.1 bounded.2.2) (by omega)
  | marked unmarked marked k =>
    exact cached_power_bound_mono _ _ _ 41 60
      (labeled_marked_intermediate_bound bound unmarked marked k bounded.1 bounded.2) (by omega)
  | markedReachable a unmarked marked k =>
    exact cached_power_bound_mono _ _ _ 54 60
      (labeled_marked_reachable_intermediate_bound bound a unmarked marked k bounded.1 bounded.2.1 bounded.2.2) (by omega)
  | source n => exact cached_power_bound_mono _ _ _ 11 60 (labeled_source_intermediate_bound bound n bounded) (by omega)
  | rooted n => exact cached_power_bound_mono _ _ _ 20 60 (labeled_rooted_intermediate_bound bound n bounded) (by omega)

end ReducibleFlow.Formal

