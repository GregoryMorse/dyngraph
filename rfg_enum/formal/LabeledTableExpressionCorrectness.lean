module
public import LabeledTableExpressions
public import StrongRootMarkedTableFormula

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem labeled_strong_expression_exact (n : Nat) :
    (labeledStrongExpression n).eval labeledTableValue = (StrongRootNumber n : Int) := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero =>
      change 1 = (StrongRootNumber 1 : Int)
      rw [strong_root_number_one]
      rfl
    | succ n =>
      simp only [labeledStrongExpression, cached_prefix_sum_eval, CachedIntExpr.eval, labeledTableValue]
      exact (strong_root_marked_table_formula (n + 1) (by omega)).symm

theorem labeled_block_expression_exact (n k : Nat) :
    (labeledBlockExpression n k).eval labeledTableValue = (RegionBlockNumber n k : Int) := by
  cases n with
  | zero =>
    cases k with
    | zero => simp [labeledBlockExpression, CachedIntExpr.eval, region_block_number_empty]
    | succ k => simp only [labeledBlockExpression, CachedIntExpr.eval, region_block_number_empty_positive,
        Int.natCast_zero, if_neg (Nat.succ_ne_zero k)]
  | succ n =>
    cases k with
    | zero => simp only [labeledBlockExpression, CachedIntExpr.eval, region_block_number_nonempty_zero, Int.natCast_zero]
    | succ k =>
      rw [region_block_number_weighted, weighted_block_number_recurrence, ← sum_map_nat_cast]
      simp only [labeledBlockExpression, cached_prefix_sum_eval, CachedIntExpr.eval, labeledTableValue]
      unfold IntPrefixSum
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      dsimp only
      rw [region_block_number_weighted, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
        Int.natCast_add, Int.natCast_one]

theorem labeled_acyclic_expression_exact (n k : Nat) :
    (labeledAcyclicExpression n k).eval labeledTableValue = (RegionAcyclicAssemblyNumber n k : Int) := by
  by_cases zero : k = 0
  · subst k
    simp only [labeledAcyclicExpression]
    exact (region_acyclic_assembly_zero_column n).symm
  · by_cases bounded : k ≤ n
    · simp only [labeledAcyclicExpression, if_neg zero, if_pos bounded, cached_prefix_sum_eval,
        CachedIntExpr.eval, labeledTableValue]
      rw [region_acyclic_assembly_number_recurrence n k (by omega) bounded]
      rfl
    · simp only [labeledAcyclicExpression, if_neg zero, if_neg bounded, CachedIntExpr.eval,
        region_acyclic_assembly_number_above_size n k (by omega), Int.natCast_zero]

theorem labeled_reachable_expression_exact (a n k : Nat) :
    (labeledReachableExpression a n k).eval labeledTableValue = (RegionReachablePoolAssemblyNumber a n k : Int) := by
  by_cases zero : k = 0
  · subst k
    simp only [labeledReachableExpression]
    exact (region_reachable_pool_zero_column_integer a n).symm
  · simp only [labeledReachableExpression, if_neg zero, cached_prefix_sum_eval, CachedIntExpr.eval, labeledTableValue]
    rw [region_reachable_pool_assembly_recurrence_all_sizes a n k]
    rfl

theorem labeled_marked_expression_exact (unmarked marked k : Nat) :
    (labeledMarkedExpression unmarked marked k).eval labeledTableValue =
      markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber unmarked marked k := by
  simp only [labeledMarkedExpression, cached_prefix_sum_eval, CachedIntExpr.eval, labeledTableValue]
  rfl

theorem labeled_marked_reachable_expression_exact (a unmarked marked k : Nat) :
    (labeledMarkedReachableExpression a unmarked marked k).eval labeledTableValue =
      MarkedReachableAssemblyNumber a unmarked marked k := by
  by_cases zero : k = 0
  · subst k
    simp only [labeledMarkedReachableExpression]
    exact (marked_reachable_assembly_number_zero_column a unmarked marked).symm
  · simp only [labeledMarkedReachableExpression, if_neg zero, cached_prefix_sum_eval, CachedIntExpr.eval, labeledTableValue]
    rw [marked_reachable_assembly_number_recurrence_all_sizes a unmarked marked k]
    rfl

theorem labeled_source_expression_exact (n : Nat) :
    (labeledSourceExpression n).eval labeledTableValue = labeledTableValue (.source n) := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [labeledSourceExpression, cached_prefix_sum_eval, CachedIntExpr.eval, labeledTableValue]
    have actual := labeled_single_source_table_formula (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))
    simp only [Nat.add_sub_cancel] at actual
    exact actual.symm

theorem labeled_rooted_expression_exact (n : Nat) :
    (labeledRootedExpression n).eval labeledTableValue = labeledTableValue (.rooted n) := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [labeledRootedExpression, CachedIntExpr.eval, labeledTableValue]
    rw [labeled_entry_edge_factor, Int.natCast_mul, Nat.add_sub_cancel]

theorem labeled_table_expression_exact (address : LabeledTableAddress) :
    (labeledTableExpression address).eval labeledTableValue = labeledTableValue address := by
  cases address with
  | binomial n k =>
    cases n with
    | zero => cases k <;> rfl
    | succ n =>
      cases k with
      | zero => rfl
      | succ k => simp only [labeledTableExpression, CachedIntExpr.eval, labeledTableValue, Binomial, Int.natCast_add]
  | dyadic n =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [labeledTableExpression, CachedIntExpr.eval, labeledTableValue, Nat.pow_succ, Int.natCast_mul]
      omega
  | strong n => exact labeled_strong_expression_exact n
  | blocks n k => exact labeled_block_expression_exact n k
  | acyclic n k => exact labeled_acyclic_expression_exact n k
  | reachable a n k => exact labeled_reachable_expression_exact a n k
  | marked unmarked marked k => exact labeled_marked_expression_exact unmarked marked k
  | markedReachable a unmarked marked k => exact labeled_marked_reachable_expression_exact a unmarked marked k
  | source n => exact labeled_source_expression_exact n
  | rooted n => exact labeled_rooted_expression_exact n

end ReducibleFlow.Formal

