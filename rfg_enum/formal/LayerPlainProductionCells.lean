module
public import LayerPlainNumericPopulationGuards

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

/-- The exact plain cell alphabet used by core.py _cls. The return bit
is the outer loop; the zero/positive physical class is the inner loop. -/
def layerPlainProductionCells (targets : Nat) (oldClass eligible : Bool) : List (Bool × Bool) :=
  let oneReturn (bit : Bool) :=
    if oldClass then [(true, bit)]
    else [(false, bit)] ++ if targets = 0 then [] else [(true, bit)]
  oneReturn false ++ if eligible then oneReturn true else []

theorem layer_plain_production_cells_nodup (targets : Nat) (oldClass eligible : Bool) :
    (layerPlainProductionCells targets oldClass eligible).Nodup := by
  cases targets <;> cases oldClass <;> cases eligible <;> simp [layerPlainProductionCells]

theorem layer_plain_production_cells_length (targets : Nat) (oldClass eligible : Bool) :
    (layerPlainProductionCells targets oldClass eligible).length ≤ 4 := by
  cases targets <;> cases oldClass <;> cases eligible <;> simp [layerPlainProductionCells]

/-- The runtime cell list is precisely the nonzero technology alphabet,
including both the old-positive and the zero-picker boundary cases. -/
theorem layer_plain_production_cells_support (targets : Nat) (oldClass eligible : Bool) (cell : Bool × Bool) :
    cell ∈ layerPlainProductionCells targets oldClass eligible ↔
      layerNumericPlainCellCoefficient targets oldClass eligible cell ≠ 0 := by
  rcases cell with ⟨positive, returns⟩
  cases targets with
  | zero =>
    cases oldClass <;> cases eligible <;> cases positive <;> cases returns <;>
      simp [layerPlainProductionCells, layerNumericPlainCellCoefficient]
  | succ n =>
    have powerLarge : 2 ≤ 2 ^ (n + 1) := by
      rw [Nat.pow_succ]
      have one : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    have nonempty : 2 ^ (n + 1) - 1 ≠ 0 := by omega
    cases oldClass <;> cases eligible <;> cases positive <;> cases returns <;>
      simp [layerPlainProductionCells, layerNumericPlainCellCoefficient, nonempty]

/-- Removing zero cells preserves an arbitrary keyed continuation
weight exactly. No cancellation or future-invariance premise is used. -/
theorem layer_plain_production_cells_weighted_sum (targets : Nat) (oldClass eligible : Bool)
    (weight : Bool × Bool → Int) :
    (layerOutgoingCellClasses.elements.map (fun cell =>
      (layerNumericPlainCellCoefficient targets oldClass eligible cell : Int) * weight cell)).sum =
    ((layerPlainProductionCells targets oldClass eligible).map (fun cell =>
      (layerNumericPlainCellCoefficient targets oldClass eligible cell : Int) * weight cell)).sum := by
  cases targets <;> cases oldClass <;> cases eligible <;>
    simp [layerPlainProductionCells, layerNumericPlainCellCoefficient, layerOutgoingCellClasses,
      productListing, listProduct, boolListing, Int.add_comm, Int.add_left_comm]

/-- A supported four-cell composition assigns zero copies to every
cell removed by the program's smaller alphabet. -/
theorem layer_plain_production_cell_count_zero (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (counts : LayerPlainSourceTag → Bool × Bool → Nat)
    (supported : layerNumericPlainRawMatrixWeight summary populations counts ≠ 0)
    (tag : LayerPlainSourceTag) (cell : Bool × Bool)
    (absent : cell ∉ layerPlainProductionCells
      (layerNumericCohortSourceData summary tag.fst).fst tag.snd.fst
      (layerNumericCohortSourceData summary tag.fst).snd) :
    counts tag cell = 0 := by
  by_cases zero : counts tag cell = 0
  · exact zero
  · have positive : 0 < counts tag cell := by omega
    have allowed := layer_numeric_plain_matrix_cell_nonzero summary populations counts supported tag cell positive
    exact False.elim (absent
      ((layer_plain_production_cells_support _ _ _ cell).mpr allowed))

end ReducibleFlow.Formal

