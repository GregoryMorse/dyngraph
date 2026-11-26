module
public import LabeledTableRanks

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def LabeledReferenceBelow (bound rank : Nat) (address : LabeledTableAddress) : Prop :=
  LabeledTableWithin bound address ∧ labeledTableRank bound address < rank

theorem labeled_binomial_reference_below (bound n k mass stage index : Nat)
    (nBound : n ≤ bound) (kBound : k ≤ bound) :
    LabeledReferenceBelow bound (labeledTableMainRank bound mass stage index) (.binomial n k) := by
  exact ⟨⟨nBound, kBound⟩, labeled_binomial_rank_before_main _ _ _ _ _ _ nBound kBound⟩

theorem labeled_dyadic_reference_below (bound exponent mass stage index : Nat)
    (exponentBound : exponent ≤ bound * bound) :
    LabeledReferenceBelow bound (labeledTableMainRank bound mass stage index) (.dyadic exponent) := by
  exact ⟨exponentBound, labeled_dyadic_rank_before_main _ _ _ _ _ exponentBound⟩

theorem labeled_strong_expression_dependencies (bound n : Nat) (positive : 0 < bound) (nBound : n ≤ bound)
    (address : LabeledTableAddress) (reference : address ∈ (labeledStrongExpression n).references) :
    LabeledReferenceBelow bound (labeledTableMainRank bound n 0 0) address := by
  cases n with
  | zero => simp [labeledStrongExpression, CachedIntExpr.references] at reference
  | succ n =>
    cases n with
    | zero => simp [labeledStrongExpression, CachedIntExpr.references] at reference
    | succ n =>
      rw [labeledStrongExpression, cached_prefix_sum_reference] at reference
      obtain ⟨m, mBound, reference⟩ := reference
      simp only [CachedIntExpr.references, List.mem_append, List.mem_singleton] at reference
      rcases reference with (same | same) | reference
      · subst address
        exact labeled_binomial_reference_below _ _ _ _ _ _ (by omega) (by omega)
      · subst address
        apply labeled_dyadic_reference_below
        have first : n + 1 - m ≤ bound := by omega
        have square : bound ≤ bound * bound := by
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left bound (show 1 ≤ bound by omega)
        omega
      · rw [cached_prefix_sum_reference] at reference
        obtain ⟨k, kBound, reference⟩ := reference
        simp only [CachedIntExpr.references, List.mem_singleton] at reference
        subst address
        constructor
        · change 1 ≤ bound ∧ n + 1 - m + m ≤ bound ∧ k ≤ bound
          omega
        · simp only [labeledTableRank]
          apply labeled_main_rank_mass_before
          · omega
          · omega
          · omega

theorem labeled_block_expression_dependencies (bound n k : Nat)
    (nBound : n ≤ bound) (kBound : k ≤ bound) (address : LabeledTableAddress)
    (reference : address ∈ (labeledBlockExpression n k).references) :
    LabeledReferenceBelow bound (labeledTableMainRank bound n 1 k) address := by
  cases n with
  | zero => simp [labeledBlockExpression, CachedIntExpr.references] at reference
  | succ n =>
    cases k with
    | zero => simp [labeledBlockExpression, CachedIntExpr.references] at reference
    | succ k =>
      rw [labeledBlockExpression, cached_prefix_sum_reference] at reference
      obtain ⟨i, iBound, reference⟩ := reference
      simp only [CachedIntExpr.references, List.mem_append, List.mem_singleton, List.not_mem_nil,
        or_false] at reference
      rcases reference with (same | same) | same
      · subst address
        exact labeled_binomial_reference_below _ _ _ _ _ _ (by omega) (by omega)
      · subst address
        constructor
        · change i + 1 ≤ bound
          omega
        · simp only [labeledTableRank]
          apply labeled_main_rank_before
          · omega
          · omega
          · omega
      · subst address
        constructor
        · change n - i ≤ bound ∧ k ≤ bound
          omega
        · simp only [labeledTableRank]
          exact labeled_main_rank_mass_before _ _ _ _ _ _ _ (by omega) (by omega) (by omega)

theorem labeled_acyclic_expression_dependencies (bound n k : Nat)
    (nBound : n ≤ bound) (kBound : k ≤ bound) (address : LabeledTableAddress)
    (reference : address ∈ (labeledAcyclicExpression n k).references) :
    LabeledReferenceBelow bound (labeledTableMainRank bound n 2 k) address := by
  by_cases zero : k = 0
  · simp [labeledAcyclicExpression, zero, CachedIntExpr.references] at reference
  · by_cases bounded : k ≤ n
    · rw [labeledAcyclicExpression, if_neg zero, if_pos bounded, cached_prefix_sum_reference] at reference
      obtain ⟨j, jBound, reference⟩ := reference
      simp only [CachedIntExpr.references, List.mem_append, List.not_mem_nil, false_or] at reference
      rw [cached_prefix_sum_reference] at reference
      obtain ⟨i, iBound, reference⟩ := reference
      simp only [CachedIntExpr.references, List.mem_append, List.mem_singleton] at reference
      rcases reference with ((same | same) | same) | same
      · subst address
        exact labeled_binomial_reference_below _ _ _ _ _ _ nBound (by omega)
      · subst address
        constructor
        · change j + 1 + i ≤ bound ∧ j + 1 ≤ bound
          omega
        · simp only [labeledTableRank]
          exact labeled_main_rank_before _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
      · subst address
        apply labeled_dyadic_reference_below
        exact Nat.mul_le_mul (by omega) (by omega)
      · subst address
        constructor
        · change n - (j + 1 + i) ≤ bound ∧ k - (j + 1) ≤ bound
          omega
        · simp only [labeledTableRank]
          exact labeled_main_rank_mass_before _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
    · simp [labeledAcyclicExpression, zero, bounded, CachedIntExpr.references] at reference

end ReducibleFlow.Formal

