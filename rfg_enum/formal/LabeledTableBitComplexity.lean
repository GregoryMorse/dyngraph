module
public import CachedProgramBitCosts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def labeledTableBitWork (model : CachedBitCostModel LabeledTableAddress) (bound : Nat) : Nat :=
  cachedProgramBitWork model labeledTableExpression (labeledTableOrderedCells bound) (fun _ => 0)

theorem labeled_table_charged_nodes_bound (bound : Nat) :
    cachedProgramChargedNodes labeledTableExpression (labeledTableOrderedCells bound) ≤ 220 * (bound + 1) ^ 7 := by
  have arithmetic := labeled_table_arithmetic_work_bound bound
  have population := labeled_table_ordered_cells_length_bound bound
  have first := positive_power_step (bound + 1) 4 (by omega)
  have second := positive_power_step (bound + 1) 5 (by omega)
  have third := positive_power_step (bound + 1) 6 (by omega)
  simp only [Nat.reduceAdd] at first second third
  rw [cached_program_charged_nodes]
  change 2 * labeledTableArithmeticWork bound + 2 * (labeledTableOrderedCells bound).length ≤ _
  omega

theorem labeled_table_bit_work_bound (model : CachedBitCostModel LabeledTableAddress)
    (bound charge : Nat) (positive : 0 < bound)
    (costs : CachedBitCostBound model (LabeledTableWithin bound) (labeledTableOperandBits bound) charge) :
    labeledTableBitWork model bound ≤ 220 * (bound + 1) ^ 7 * charge := by
  have execution := cached_program_bit_work_bound model (LabeledTableWithin bound) (labeledTableOperandBits bound)
    charge costs labeledTableExpression (labeledTableOrderedCells bound) (fun _ => 0)
    (fun address member => (labeled_table_ordered_cells_member bound address).mp member)
    (fun target member address reference =>
      (labeled_table_expression_dependencies bound positive target
        ((labeled_table_ordered_cells_member bound target).mp member) address reference).1)
    (labeled_cached_operand_bit_bound bound positive)
  exact Nat.le_trans execution (Nat.mul_le_mul_right charge (labeled_table_charged_nodes_bound bound))

def fixedWordBitCostModel (multiplication : Nat → Nat) (bits : Nat) : CachedBitCostModel LabeledTableAddress where
  literal := fun _ => 8 * bits
  read := fun _ _ => 8 * bits
  store := fun _ _ => 8 * bits
  add := fun _ _ => 8 * bits
  sub := fun _ _ => 8 * bits
  mul := fun _ _ => multiplication bits

theorem fixed_word_bit_cost_bound (multiplication : Nat → Nat) (bits : Nat)
    (domain : LabeledTableAddress → Prop) (dominates : bits ≤ multiplication bits) :
    CachedBitCostBound (fixedWordBitCostModel multiplication bits) domain bits (8 * multiplication bits) := by
  constructor
  · intro value _; exact Nat.mul_le_mul_left 8 dominates
  · intro address _ value _; exact Nat.mul_le_mul_left 8 dominates
  · intro address _ value _; exact Nat.mul_le_mul_left 8 dominates
  · intro first second _ _; exact Nat.mul_le_mul_left 8 dominates
  · intro first second _ _; exact Nat.mul_le_mul_left 8 dominates
  · intro first second _ _; change multiplication bits ≤ 8 * multiplication bits; omega

theorem labeled_table_word_bit_work_bound (multiplication : Nat → Nat) (bound : Nat) (positive : 0 < bound)
    (dominates : labeledTableOperandBits bound ≤ multiplication (labeledTableOperandBits bound)) :
    labeledTableBitWork (fixedWordBitCostModel multiplication (labeledTableOperandBits bound)) bound ≤
      1760 * (bound + 1) ^ 7 * multiplication (labeledTableOperandBits bound) := by
  have work := labeled_table_bit_work_bound (fixedWordBitCostModel multiplication (labeledTableOperandBits bound)) bound
    (8 * multiplication (labeledTableOperandBits bound)) positive
    (fixed_word_bit_cost_bound multiplication (labeledTableOperandBits bound) (LabeledTableWithin bound) dominates)
  have identity : 220 * (bound + 1) ^ 7 * (8 * multiplication (labeledTableOperandBits bound)) =
      1760 * (bound + 1) ^ 7 * multiplication (labeledTableOperandBits bound) := by
    change 220 * (bound + 1) ^ 7 * (8 * multiplication (labeledTableOperandBits bound)) =
      (220 * 8) * (bound + 1) ^ 7 * multiplication (labeledTableOperandBits bound)
    ac_rfl
  rw [identity] at work
  exact work

theorem labeled_operand_bits_relative_bound (bound : Nat) (positive : 0 < bound) :
    labeledTableOperandBits bound ≤ 248 * (bound * bound) := by
  have bits := labeled_table_operand_bits_quadratic bound
  have widths := Nat.mul_le_mul (show bound + 1 ≤ 2 * bound by omega) (show bound + 1 ≤ 2 * bound by omega)
  have expansion : (2 * bound) * (2 * bound) = 4 * (bound * bound) := by
    change (2 * bound) * (2 * bound) = (2 * 2) * (bound * bound)
    ac_rfl
  rw [expansion] at widths
  rw [Nat.pow_succ, Nat.pow_one] at bits
  omega

theorem labeled_table_bit_complexity_bound (multiplication : Nat → Nat) (growth bound : Nat) (positive : 0 < bound)
    (dominates : labeledTableOperandBits bound ≤ multiplication (labeledTableOperandBits bound))
    (monotone : ∀ first second, first ≤ second → multiplication first ≤ multiplication second)
    (scales : ∀ size, 0 < size → multiplication (248 * size) ≤ growth * multiplication size) :
    labeledTableBitWork (fixedWordBitCostModel multiplication (labeledTableOperandBits bound)) bound ≤
      (225280 * growth) * (bound ^ 7 * multiplication (bound * bound)) := by
  have work := labeled_table_word_bit_work_bound multiplication bound positive dominates
  have bits := monotone _ _ (labeled_operand_bits_relative_bound bound positive)
  have squarePositive : 0 < bound * bound := Nat.mul_pos positive positive
  have scaled := scales (bound * bound) squarePositive
  have widths := Nat.pow_le_pow_left (show bound + 1 ≤ 2 * bound by omega) 7
  rw [Nat.mul_pow] at widths
  have arithmetic := Nat.mul_le_mul_left 1760 widths
  have total := Nat.mul_le_mul arithmetic (Nat.le_trans bits scaled)
  have identity : (1760 * (2 ^ 7 * bound ^ 7)) * (growth * multiplication (bound * bound)) =
      (225280 * growth) * (bound ^ 7 * multiplication (bound * bound)) := by
    change (1760 * (128 * bound ^ 7)) * (growth * multiplication (bound * bound)) =
      ((1760 * 128) * growth) * (bound ^ 7 * multiplication (bound * bound))
    ac_rfl
  rw [identity] at total
  exact Nat.le_trans work total

end ReducibleFlow.Formal

