module
public import CachedExpressionPrograms
public import LabeledTableOperationBounds

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def labeledTableCache (bound : Nat) : LabeledTableAddress → Int :=
  executeCachedExpressions labeledTableExpression (labeledTableOrderedCells bound) (fun _ => 0)

def labeledTableArithmeticWork (bound : Nat) : Nat :=
  cachedProgramOperations labeledTableExpression (labeledTableOrderedCells bound)

theorem labeled_table_cache_exact (bound : Nat) (positive : 0 < bound)
    (address : LabeledTableAddress) (bounded : LabeledTableWithin bound address) :
    labeledTableCache bound address = labeledTableValue address := by
  exact cached_program_complete_correct (LabeledTableWithin bound) (labeledTableRank bound)
    labeledTableExpression labeledTableValue (labeledTableOrderedCells bound) (fun _ => 0)
    (labeled_table_ordered_cells_member bound) (labeled_table_ordered_cells_sorted bound)
    (fun target _ => labeled_table_expression_exact target)
    (fun target within => labeled_table_expression_dependencies bound positive target within) address bounded

theorem labeled_table_cached_strong_count (bound n : Nat) (positive : 0 < bound) (nBound : n ≤ bound) :
    labeledTableCache bound (.strong n) = (StrongRootNumber n : Int) :=
  labeled_table_cache_exact bound positive (.strong n) nBound

theorem labeled_table_cached_source_count (bound n : Nat) (nBound : n + 1 ≤ bound) :
    labeledTableCache bound (.source (n + 1)) =
      (simpleLabeledCount (finListing (n + 1)) (RootedSource ⟨0, Nat.zero_lt_succ n⟩) : Int) :=
  labeled_table_cache_exact bound (by omega) (.source (n + 1)) nBound

theorem labeled_table_cached_rooted_count (bound n : Nat) (nBound : n + 1 ≤ bound) :
    labeledTableCache bound (.rooted (n + 1)) =
      (simpleLabeledCount (finListing (n + 1)) (RootedReducible ⟨0, Nat.zero_lt_succ n⟩) : Int) :=
  labeled_table_cache_exact bound (by omega) (.rooted (n + 1)) nBound

theorem labeled_table_arithmetic_work_bound (bound : Nat) :
    labeledTableArithmeticWork bound ≤ 100 * (bound + 1) ^ 7 := by
  have terms := sum_map_weight_le (labeledTableOrderedCells bound)
    (fun target => (labeledTableExpression target).operations) (fun _ => 10 * (bound + 1) ^ 3)
    (fun target member => labeled_table_cell_operation_bound bound target
      ((labeled_table_ordered_cells_member bound target).mp member))
  rw [sum_map_constant] at terms
  have population := Nat.mul_le_mul_right (10 * (bound + 1) ^ 3) (labeled_table_ordered_cells_length_bound bound)
  have polynomial : (10 * (bound + 1) ^ 4) * (10 * (bound + 1) ^ 3) = 100 * (bound + 1) ^ 7 := by
    change (10 * (bound + 1) ^ 4) * (10 * (bound + 1) ^ 3) = (10 * 10) * (bound + 1) ^ (4 + 3)
    rw [Nat.pow_add]
    ac_rfl
  rw [polynomial] at population
  exact Nat.le_trans terms population

theorem labeled_table_cached_counting_and_work (bound : Nat) (positive : 0 < bound) :
    (∀ address, LabeledTableWithin bound address → labeledTableCache bound address = labeledTableValue address) ∧
      labeledTableArithmeticWork bound ≤ 100 * (bound + 1) ^ 7 := by
  exact ⟨labeled_table_cache_exact bound positive, labeled_table_arithmetic_work_bound bound⟩

end ReducibleFlow.Formal

