module
public import LabeledTableReachableDependencies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem labeled_source_expression_dependencies (bound n : Nat) (positive : 0 < bound) (nBound : n ≤ bound)
    (address : LabeledTableAddress) (reference : address ∈ (labeledSourceExpression n).references) :
    LabeledReferenceBelow bound (labeledTableMainRank bound n 6 0) address := by
  cases n with
  | zero => simp [labeledSourceExpression, CachedIntExpr.references] at reference
  | succ n =>
    rw [labeledSourceExpression, cached_prefix_sum_reference] at reference
    obtain ⟨k, kBound, reference⟩ := reference
    simp only [CachedIntExpr.references, List.mem_singleton] at reference
    subst address
    constructor
    · change 1 ≤ bound ∧ n ≤ bound ∧ k ≤ bound
      omega
    · simp only [labeledTableRank]
      exact labeled_main_rank_mass_before _ _ _ _ _ _ _ (by omega) (by omega) (by omega)

theorem labeled_rooted_expression_dependencies (bound n : Nat) (positive : 0 < bound) (nBound : n ≤ bound)
    (address : LabeledTableAddress) (reference : address ∈ (labeledRootedExpression n).references) :
    LabeledReferenceBelow bound (labeledTableMainRank bound n 7 0) address := by
  cases n with
  | zero => simp [labeledRootedExpression, CachedIntExpr.references] at reference
  | succ n =>
    simp only [labeledRootedExpression, CachedIntExpr.references, List.mem_append, List.mem_singleton] at reference
    rcases reference with same | same
    · subst address
      apply labeled_dyadic_reference_below
      have square : bound ≤ bound * bound := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left bound (show 1 ≤ bound by omega)
      omega
    · subst address
      constructor
      · exact nBound
      · simp only [labeledTableRank]
        exact labeled_main_rank_stage_before _ _ _ _ _ _ (by omega) (by omega)

theorem labeled_table_expression_dependencies (bound : Nat) (positive : 0 < bound)
    (parent : LabeledTableAddress) (bounded : LabeledTableWithin bound parent) (address : LabeledTableAddress)
    (reference : address ∈ (labeledTableExpression parent).references) :
    LabeledReferenceBelow bound (labeledTableRank bound parent) address := by
  cases parent with
  | binomial n k =>
    cases n with
    | zero => simp [labeledTableExpression, CachedIntExpr.references] at reference
    | succ n =>
      cases k with
      | zero => simp [labeledTableExpression, CachedIntExpr.references] at reference
      | succ k =>
        change n + 1 ≤ bound ∧ k + 1 ≤ bound at bounded
        simp only [labeledTableExpression, CachedIntExpr.references, List.mem_append, List.mem_singleton] at reference
        rcases reference with same | same
        · subst address
          constructor
          · change n ≤ bound ∧ k ≤ bound
            omega
          · simp only [labeledTableRank]
            have earlier := bounded_rank_slot_before (bound + 1) n (n + 1) k (k + 1) (by omega) (by omega)
            omega
        · subst address
          constructor
          · change n ≤ bound ∧ k + 1 ≤ bound
            omega
          · simp only [labeledTableRank]
            have earlier := bounded_rank_slot_before (bound + 1) n (n + 1) (k + 1) (k + 1) (by omega) (by omega)
            omega
  | dyadic exponent =>
    cases exponent with
    | zero => simp [labeledTableExpression, CachedIntExpr.references] at reference
    | succ exponent =>
      change exponent + 1 ≤ bound * bound at bounded
      simp only [labeledTableExpression, CachedIntExpr.references, List.mem_append, List.mem_singleton, or_self] at reference
      subst address
      constructor
      · change exponent ≤ bound * bound
        omega
      · simp only [labeledTableRank]
        omega
  | strong n => exact labeled_strong_expression_dependencies _ _ positive bounded _ reference
  | blocks n k => exact labeled_block_expression_dependencies _ _ _ bounded.1 bounded.2 _ reference
  | acyclic n k => exact labeled_acyclic_expression_dependencies _ _ _ bounded.1 bounded.2 _ reference
  | reachable a n k => exact labeled_reachable_expression_dependencies _ _ _ _ bounded.1 bounded.2.1 bounded.2.2 _ reference
  | marked unmarked marked k => exact labeled_marked_expression_dependencies _ _ _ _ bounded.1 bounded.2 _ reference
  | markedReachable a unmarked marked k =>
    exact labeled_marked_reachable_expression_dependencies _ _ _ _ _ bounded.1 bounded.2.1 bounded.2.2 _ reference
  | source n => exact labeled_source_expression_dependencies _ _ positive bounded _ reference
  | rooted n => exact labeled_rooted_expression_dependencies _ _ positive bounded _ reference

end ReducibleFlow.Formal

