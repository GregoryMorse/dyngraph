module
public import LabeledTableBasicDependencies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem labeled_reachable_expression_dependencies (bound a n k : Nat)
    (aBound : a ≤ bound) (nBound : n ≤ bound) (kBound : k ≤ bound) (address : LabeledTableAddress)
    (reference : address ∈ (labeledReachableExpression a n k).references) :
    LabeledReferenceBelow bound (labeledTableMainRank bound n 4 k) address := by
  by_cases zero : k = 0
  · simp [labeledReachableExpression, zero, CachedIntExpr.references] at reference
  · rw [labeledReachableExpression, if_neg zero] at reference
    simp only [CachedIntExpr.references, List.mem_append, List.mem_singleton] at reference
    rcases reference with (same | same) | reference
    · subst address
      exact labeled_dyadic_reference_below _ _ _ _ _ (Nat.mul_le_mul aBound kBound)
    · subst address
      constructor
      · exact ⟨nBound, kBound⟩
      · simp only [labeledTableRank]
        exact labeled_main_rank_stage_before _ _ _ _ _ _ kBound (by omega)
    · rw [cached_prefix_sum_reference] at reference
      obtain ⟨m, mBound, reference⟩ := reference
      rw [cached_prefix_sum_reference] at reference
      obtain ⟨s, sBound, reference⟩ := reference
      simp only [CachedIntExpr.references, List.mem_append, List.mem_singleton] at reference
      rcases reference with ((same | same) | same) | same
      · subst address
        exact labeled_binomial_reference_below _ _ _ _ _ _ nBound (by omega)
      · subst address
        constructor
        · exact ⟨aBound, by omega, by omega⟩
        · simp only [labeledTableRank]
          exact labeled_main_rank_before _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
      · subst address
        exact labeled_dyadic_reference_below _ _ _ _ _ (Nat.mul_le_mul (by omega) (by omega))
      · subst address
        constructor
        · change n - s ≤ bound ∧ k - m ≤ bound
          omega
        · simp only [labeledTableRank]
          exact labeled_main_rank_before _ _ _ _ _ _ _ (by omega) (by omega) (by omega)

theorem labeled_marked_expression_dependencies (bound unmarked marked k : Nat)
    (massBound : unmarked + marked ≤ bound) (kBound : k ≤ bound) (address : LabeledTableAddress)
    (reference : address ∈ (labeledMarkedExpression unmarked marked k).references) :
    LabeledReferenceBelow bound (labeledTableMainRank bound (unmarked + marked) 3 k) address := by
  rw [labeledMarkedExpression, cached_prefix_sum_reference] at reference
  obtain ⟨m, mBound, reference⟩ := reference
  simp only [CachedIntExpr.references, List.mem_append, List.mem_singleton, List.not_mem_nil,
    false_or] at reference
  rcases reference with (same | same) | same
  · subst address
    constructor
    · change unmarked ≤ bound ∧ k - m ≤ bound
      omega
    · simp only [labeledTableRank]
      exact labeled_main_rank_before _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
  · subst address
    constructor
    · change marked ≤ bound ∧ m ≤ bound
      omega
    · simp only [labeledTableRank]
      exact labeled_main_rank_before _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
  · subst address
    exact labeled_dyadic_reference_below _ _ _ _ _ (Nat.mul_le_mul (by omega) (by omega))

theorem labeled_marked_reachable_expression_dependencies (bound a unmarked marked k : Nat)
    (aBound : a ≤ bound) (massBound : unmarked + marked ≤ bound) (kBound : k ≤ bound)
    (address : LabeledTableAddress)
    (reference : address ∈ (labeledMarkedReachableExpression a unmarked marked k).references) :
    LabeledReferenceBelow bound (labeledTableMainRank bound (unmarked + marked) 5 k) address := by
  by_cases zero : k = 0
  · simp [labeledMarkedReachableExpression, zero, CachedIntExpr.references] at reference
  · rw [labeledMarkedReachableExpression, if_neg zero] at reference
    simp only [CachedIntExpr.references, List.mem_append, List.mem_singleton] at reference
    rcases reference with (same | same) | reference
    · subst address
      exact labeled_dyadic_reference_below _ _ _ _ _ (Nat.mul_le_mul aBound kBound)
    · subst address
      constructor
      · exact ⟨massBound, kBound⟩
      · simp only [labeledTableRank]
        exact labeled_main_rank_stage_before _ _ _ _ _ _ kBound (by omega)
    · rw [cached_prefix_sum_reference] at reference
      obtain ⟨m, mBound, reference⟩ := reference
      rw [cached_prefix_sum_reference] at reference
      obtain ⟨i, iBound, reference⟩ := reference
      rw [cached_prefix_sum_reference] at reference
      obtain ⟨j, jBound, reference⟩ := reference
      simp only [CachedIntExpr.references, List.mem_append, List.mem_singleton] at reference
      rcases reference with (((same | same) | same) | same) | same
      · subst address
        exact labeled_binomial_reference_below _ _ _ _ _ _ (by omega) (by omega)
      · subst address
        exact labeled_binomial_reference_below _ _ _ _ _ _ (by omega) (by omega)
      · subst address
        constructor
        · change a ≤ bound ∧ i + j ≤ bound ∧ m ≤ bound
          omega
        · simp only [labeledTableRank]
          exact labeled_main_rank_before _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
      · subst address
        exact labeled_dyadic_reference_below _ _ _ _ _ (Nat.mul_le_mul (by omega) (by omega))
      · subst address
        constructor
        · change unmarked - i + (marked - j) ≤ bound ∧ k - m ≤ bound
          omega
        · simp only [labeledTableRank]
          exact labeled_main_rank_before _ _ _ _ _ _ _ (by omega) (by omega) (by omega)

end ReducibleFlow.Formal

