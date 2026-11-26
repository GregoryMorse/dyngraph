module
public import CachedPowerBounds
public import LabeledTableStoredMagnitudes

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def labeledOperandScale (bound : Nat) : Nat := (bound + 1) * (bound + 1)

theorem labeled_operand_scale_positive (bound : Nat) : 1 ≤ labeledOperandScale bound := by
  change 1 * 1 ≤ (bound + 1) * (bound + 1)
  exact Nat.mul_le_mul (show 1 ≤ bound + 1 by omega) (show 1 ≤ bound + 1 by omega)

theorem labeled_prefix_power_size (bound n : Nat) (bounded : n ≤ bound + 1) :
    n ≤ 2 ^ labeledOperandScale bound :=
  Nat.le_trans bounded (width_le_square_power_two (bound + 1) (by omega))

theorem labeled_read_power_bound (bound : Nat) (address : LabeledTableAddress)
    (bounded : LabeledTableWithin bound address) :
    CachedPowerBounded (.read address) labeledTableValue (labeledOperandScale bound) 10 :=
  cached_read_operand_bound labeledTableValue address _ (labeled_table_stored_magnitude_bound bound address bounded)

theorem labeled_small_literal_power_bound (bound : Nat) (value : Int)
    (bounded : value.natAbs ≤ bound + 1) :
    CachedPowerBounded (.literal value) labeledTableValue (labeledOperandScale bound) 10 := by
  apply cached_literal_operand_bound
  have size := labeled_prefix_power_size bound (bound + 1) (by omega)
  have larger : 2 ^ labeledOperandScale bound ≤ 2 ^ (10 * labeledOperandScale bound) :=
    Nat.pow_le_pow_of_le (by omega) (by omega)
  exact Nat.le_trans bounded (Nat.le_trans size larger)

theorem labeled_zero_literal_power_bound (bound exponent : Nat) :
    CachedPowerBounded (.literal 0) labeledTableValue (labeledOperandScale bound) exponent :=
  cached_literal_operand_bound labeledTableValue 0 _ (Nat.zero_le _)

theorem labeled_one_literal_power_bound (bound exponent : Nat) :
    CachedPowerBounded (.literal 1) labeledTableValue (labeledOperandScale bound) exponent :=
  cached_literal_operand_bound labeledTableValue 1 _ Nat.one_le_two_pow

theorem labeled_indicator_literal_power_bound (bound exponent : Nat) (condition : Prop) [Decidable condition] :
    CachedPowerBounded (.literal (if condition then 1 else 0)) labeledTableValue (labeledOperandScale bound) exponent := by
  split
  · exact labeled_one_literal_power_bound bound exponent
  · exact labeled_zero_literal_power_bound bound exponent

end ReducibleFlow.Formal

