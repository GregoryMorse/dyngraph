module
public import LabeledTableExpressionCorrectness

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem labeled_strong_expression_operations (n : Nat) :
    (labeledStrongExpression n).operations = if n < 2 then 0 else n * (n + 3) := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [labeledStrongExpression, if_neg (by omega)]
      apply cached_prefix_sum_constant_cost
      intro m _
      simp only [CachedIntExpr.operations]
      rw [cached_prefix_sum_constant_cost (n + 2) 0 _ (by intro k _; rfl)]
      simp only [Nat.mul_one, Nat.zero_add]
      omega

theorem labeled_block_expression_operations (n k : Nat) :
    (labeledBlockExpression n k).operations = if n = 0 ∨ k = 0 then 0 else 4 * n := by
  cases n with
  | zero => simp [labeledBlockExpression, CachedIntExpr.operations]
  | succ n =>
    cases k with
    | zero => simp [labeledBlockExpression, CachedIntExpr.operations]
    | succ k =>
      rw [labeledBlockExpression, if_neg (by omega), Nat.mul_comm 4]
      exact cached_prefix_sum_constant_cost (n + 1) 3 _ (by intro i _; rfl)

theorem labeled_acyclic_expression_operations (n k : Nat) :
    (labeledAcyclicExpression n k).operations =
      if k = 0 ∨ n < k then 0 else k * (2 + 4 * (n - k + 1)) := by
  by_cases zero : k = 0
  · subst k
    simp [labeledAcyclicExpression, CachedIntExpr.operations]
  · by_cases bounded : k ≤ n
    · rw [labeledAcyclicExpression, if_neg zero, if_pos bounded, if_neg (by omega)]
      apply cached_prefix_sum_constant_cost
      intro j _
      simp only [CachedIntExpr.operations]
      rw [cached_prefix_sum_constant_cost (n - k + 1) 3 _ (by intro i _; rfl)]
      rw [Nat.mul_comm (n - k + 1) 4]
      simp only [Nat.mul_add, Nat.mul_one]
      change 0 + (4 * (n - k) + 4) + 1 = 2 + (4 * (n - k) + 3)
      omega
    · simp [labeledAcyclicExpression, zero, bounded, show n < k by omega, CachedIntExpr.operations]

theorem labeled_reachable_expression_operations (a n k : Nat) :
    (labeledReachableExpression a n k).operations =
      if k = 0 then 0 else 2 + k * (1 + 4 * (n + 1)) := by
  by_cases zero : k = 0
  · subst k
    simp [labeledReachableExpression, CachedIntExpr.operations]
  · rw [labeledReachableExpression, if_neg zero, if_neg zero]
    simp only [CachedIntExpr.operations]
    rw [cached_prefix_sum_constant_cost k (4 * (n + 1)) _ (by
      intro m _
      rw [cached_prefix_sum_constant_cost (n + 1) 3 _ (by intro s _; rfl), Nat.mul_comm])]
    simp only [Nat.add_comm, Nat.zero_add]
    omega

theorem labeled_marked_expression_operations (unmarked marked k : Nat) :
    (labeledMarkedExpression unmarked marked k).operations = 4 * (k + 1) := by
  rw [labeledMarkedExpression, Nat.mul_comm 4]
  exact cached_prefix_sum_constant_cost (k + 1) 3 _ (by intro m _; rfl)

theorem labeled_marked_reachable_expression_operations (a unmarked marked k : Nat) :
    (labeledMarkedReachableExpression a unmarked marked k).operations =
      if k = 0 then 0 else 2 + k * (1 + (unmarked + 1) * (1 + 5 * (marked + 1))) := by
  by_cases zero : k = 0
  · subst k
    simp [labeledMarkedReachableExpression, CachedIntExpr.operations]
  · rw [labeledMarkedReachableExpression, if_neg zero, if_neg zero]
    simp only [CachedIntExpr.operations]
    rw [cached_prefix_sum_constant_cost k ((unmarked + 1) * (1 + 5 * (marked + 1))) _ (by
      intro m _
      apply cached_prefix_sum_constant_cost
      intro i _
      rw [cached_prefix_sum_constant_cost (marked + 1) 4 _ (by intro j _; rfl), Nat.mul_comm]
      simp only [Nat.mul_add, Nat.mul_one]
      change 5 * marked + 5 = 1 + (5 * marked + 4)
      omega)]
    simp only [Nat.add_comm, Nat.zero_add]
    omega

theorem labeled_source_expression_operations (n : Nat) :
    (labeledSourceExpression n).operations = n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [labeledSourceExpression, cached_prefix_sum_constant_cost (n + 1) 0 _ (by intro k _; rfl)]
    exact Nat.mul_one _

theorem labeled_rooted_expression_operations (n : Nat) :
    (labeledRootedExpression n).operations = if n = 0 then 0 else 1 := by
  cases n <;> rfl

theorem labeled_binomial_expression_operations (n k : Nat) :
    (labeledTableExpression (.binomial n k)).operations = if n = 0 ∨ k = 0 then 0 else 1 := by
  cases n with
  | zero => simp [labeledTableExpression, CachedIntExpr.operations]
  | succ n => cases k <;> simp [labeledTableExpression, CachedIntExpr.operations]

theorem labeled_dyadic_expression_operations (exponent : Nat) :
    (labeledTableExpression (.dyadic exponent)).operations = if exponent = 0 then 0 else 1 := by
  cases exponent <;> rfl

end ReducibleFlow.Formal

