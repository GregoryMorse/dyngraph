module
public import LabeledTableCells
public import ForestMassBounds

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem positive_cube_summands (width : Nat) (positive : 1 ≤ width) :
    1 ≤ width ^ 3 ∧ width ≤ width ^ 3 ∧ width ^ 2 ≤ width ^ 3 := by
  have first := positive_power_step width 1 positive
  have second := positive_power_step width 2 positive
  simp only [Nat.pow_one, Nat.reduceAdd] at first second
  omega

theorem marked_transition_polynomial_bound (width k unmarked marked : Nat)
    (positive : 1 ≤ width) (kBound : k ≤ width) (uBound : unmarked ≤ width) (vBound : marked ≤ width) :
    2 + k * (1 + unmarked * (1 + 5 * marked)) ≤ 10 * width ^ 3 := by
  have inner := Nat.mul_le_mul uBound (Nat.add_le_add_left (Nat.mul_le_mul_left 5 vBound) 1)
  have outer := Nat.mul_le_mul kBound (Nat.add_le_add_left inner 1)
  have summands := positive_cube_summands width positive
  have expanded : width * (1 + width * (1 + 5 * width)) = width + width ^ 2 + 5 * width ^ 3 := by
    simp only [Nat.mul_add, Nat.mul_one, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    ac_rfl
  rw [expanded] at outer
  omega

theorem reachable_transition_polynomial_bound (width k n : Nat)
    (positive : 1 ≤ width) (kBound : k ≤ width) (nBound : n ≤ width) :
    2 + k * (1 + 4 * n) ≤ 10 * width ^ 3 := by
  have product := Nat.mul_le_mul kBound (Nat.add_le_add_left (Nat.mul_le_mul_left 4 nBound) 1)
  have summands := positive_cube_summands width positive
  have expanded : width * (1 + 4 * width) = width + 4 * width ^ 2 := by
    simp only [Nat.mul_add, Nat.mul_one, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    ac_rfl
  rw [expanded] at product
  omega

theorem acyclic_transition_polynomial_bound (width k n : Nat)
    (positive : 1 ≤ width) (kBound : k ≤ width) (nBound : n ≤ width) :
    k * (2 + 4 * n) ≤ 10 * width ^ 3 := by
  have product := Nat.mul_le_mul kBound (Nat.add_le_add_left (Nat.mul_le_mul_left 4 nBound) 2)
  have summands := positive_cube_summands width positive
  have expanded : width * (2 + 4 * width) = 2 * width + 4 * width ^ 2 := by
    simp only [Nat.mul_add, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    ac_rfl
  rw [expanded] at product
  omega

theorem strong_transition_polynomial_bound (width n : Nat)
    (positive : 1 ≤ width) (nBound : n ≤ width) :
    n * (n + 3) ≤ 10 * width ^ 3 := by
  have product := Nat.mul_le_mul nBound (Nat.add_le_add_right nBound 3)
  have summands := positive_cube_summands width positive
  have expanded : width * (width + 3) = width ^ 2 + 3 * width := by
    simp only [Nat.mul_add, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    ac_rfl
  rw [expanded] at product
  omega

theorem labeled_table_cell_operation_bound (bound : Nat) (address : LabeledTableAddress)
    (bounded : LabeledTableWithin bound address) :
    (labeledTableExpression address).operations ≤ 10 * (bound + 1) ^ 3 := by
  have summands := positive_cube_summands (bound + 1) (by omega)
  cases address with
  | binomial n k => rw [labeled_binomial_expression_operations]; split <;> omega
  | dyadic exponent => rw [labeled_dyadic_expression_operations]; split <;> omega
  | strong n =>
    change (labeledStrongExpression n).operations ≤ _
    rw [labeled_strong_expression_operations]
    split
    · omega
    · exact strong_transition_polynomial_bound _ _ (by omega) (by exact Nat.le_trans bounded (by omega))
  | blocks n k =>
    change (labeledBlockExpression n k).operations ≤ _
    rw [labeled_block_expression_operations]
    split
    · omega
    · have small := bounded.1
      omega
  | acyclic n k =>
    change (labeledAcyclicExpression n k).operations ≤ _
    rw [labeled_acyclic_expression_operations]
    split
    · omega
    · exact acyclic_transition_polynomial_bound _ _ _ (by omega) (by have h := bounded.2; omega)
        (by have h := bounded.1; omega)
  | reachable a n k =>
    change (labeledReachableExpression a n k).operations ≤ _
    rw [labeled_reachable_expression_operations]
    split
    · omega
    · exact reachable_transition_polynomial_bound _ _ _ (by omega) (by have h := bounded.2.2; omega)
        (by have h := bounded.2.1; omega)
  | marked unmarked marked k =>
    change (labeledMarkedExpression unmarked marked k).operations ≤ _
    rw [labeled_marked_expression_operations]
    have small := bounded.2
    omega
  | markedReachable a unmarked marked k =>
    change (labeledMarkedReachableExpression a unmarked marked k).operations ≤ _
    rw [labeled_marked_reachable_expression_operations]
    split
    · omega
    · exact marked_transition_polynomial_bound _ _ _ _ (by omega) (by have h := bounded.2.2; omega)
        (by have h := bounded.2.1; omega) (by have h := bounded.2.1; omega)
  | source n =>
    change (labeledSourceExpression n).operations ≤ _
    rw [labeled_source_expression_operations]
    change n ≤ bound at bounded
    omega
  | rooted n =>
    change (labeledRootedExpression n).operations ≤ _
    rw [labeled_rooted_expression_operations]
    split <;> omega

end ReducibleFlow.Formal

