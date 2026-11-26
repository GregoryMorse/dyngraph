module
public import CachedExecutionBounds
public import LabeledTableIntermediateBounds

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def labeledTableIntermediates (bound : Nat) : List Int :=
  cachedExecutionIntermediates labeledTableExpression (labeledTableOrderedCells bound) (fun _ => 0)

def IntegerFitsSignedBits (value : Int) (bits : Nat) : Prop := value.natAbs < 2 ^ (bits - 1)

def labeledTableOperandBits (bound : Nat) : Nat := 60 * labeledOperandScale bound + 2

theorem labeled_cached_operand_magnitude_bound (bound : Nat) (positive : 0 < bound)
    (value : Int) (member : value ∈ labeledTableIntermediates bound) :
    value.natAbs ≤ 2 ^ (60 * labeledOperandScale bound) := by
  exact cached_program_complete_operand_bound (LabeledTableWithin bound) (labeledTableRank bound)
    labeledTableExpression labeledTableValue (labeledTableOrderedCells bound) (fun _ => 0)
    (2 ^ (60 * labeledOperandScale bound)) (labeled_table_ordered_cells_member bound)
    (labeled_table_ordered_cells_sorted bound) (fun target _ => labeled_table_expression_exact target)
    (fun target within => labeled_table_expression_dependencies bound positive target within)
    (labeled_table_expression_intermediate_bound bound) value member

theorem magnitude_power_implies_signed_bits (value : Int) (exponent : Nat)
    (bounded : value.natAbs ≤ 2 ^ exponent) : IntegerFitsSignedBits value (exponent + 2) := by
  unfold IntegerFitsSignedBits
  rw [show exponent + 2 - 1 = exponent + 1 by omega, Nat.pow_succ]
  have powerPositive : 1 ≤ 2 ^ exponent := Nat.one_le_two_pow
  omega

theorem labeled_cached_operand_bit_bound (bound : Nat) (positive : 0 < bound)
    (value : Int) (member : value ∈ labeledTableIntermediates bound) :
    IntegerFitsSignedBits value (labeledTableOperandBits bound) :=
  magnitude_power_implies_signed_bits value _ (labeled_cached_operand_magnitude_bound bound positive value member)

theorem labeled_table_operand_bits_quadratic (bound : Nat) :
    labeledTableOperandBits bound ≤ 62 * (bound + 1) ^ 2 := by
  have positive := labeled_operand_scale_positive bound
  change 60 * labeledOperandScale bound + 2 ≤ _
  rw [Nat.pow_succ, Nat.pow_one]
  change 60 * labeledOperandScale bound + 2 ≤ 62 * labeledOperandScale bound
  omega

theorem labeled_table_operands_all_quadratic (bound : Nat) (positive : 0 < bound) :
    (∀ value, value ∈ labeledTableIntermediates bound → IntegerFitsSignedBits value (labeledTableOperandBits bound)) ∧
      labeledTableOperandBits bound ≤ 62 * (bound + 1) ^ 2 :=
  ⟨labeled_cached_operand_bit_bound bound positive, labeled_table_operand_bits_quadratic bound⟩

end ReducibleFlow.Formal

