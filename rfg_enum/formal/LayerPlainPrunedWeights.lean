module
public import LayerPlainPrunedRows

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def layerPlainFourRowCoefficient (total targets : Nat) (oldClass eligible : Bool)
    (row : NumericPopulationRow total layerOutgoingCellClasses) : Nat :=
  numericColorPopulationCoefficient total layerOutgoingCellClasses.elements
    (fun cell => (row.val cell).val) *
    (layerOutgoingCellClasses.elements.map (fun cell =>
      layerNumericPlainCellCoefficient targets oldClass eligible cell ^ (row.val cell).val)).prod

/-- Exactly the production sequential-binomial weight multiplied by
the technology-cell powers, over the variable-size alphabet. -/
def layerPlainPrunedRowCoefficient (total targets : Nat) (oldClass eligible : Bool)
    (row : LayerPlainPrunedRow total targets oldClass eligible) : Nat :=
  numericSequentialMultinomial total
    (numericPopulationParts total (layerPlainProductionCellListing targets oldClass eligible) row).val *
    ((layerPlainProductionCellListing targets oldClass eligible).elements.map (fun cell =>
      layerNumericPlainCellCoefficient targets oldClass eligible cell.val ^ (row.val cell).val)).prod

theorem layer_plain_pruned_row_coefficient (total targets : Nat) (oldClass eligible : Bool)
    (row : LayerPlainPrunedRow total targets oldClass eligible) :
    layerPlainFourRowCoefficient total targets oldClass eligible
      (layerPlainPrunedRowExtend total targets oldClass eligible row).val =
      layerPlainPrunedRowCoefficient total targets oldClass eligible row := by
  unfold layerPlainFourRowCoefficient layerPlainPrunedRowCoefficient
  rw [← layer_plain_pruned_row_sequential_weight total targets oldClass eligible row]
  apply congrArg (fun factor : Nat =>
    numericSequentialMultinomial total
      (numericPopulationParts total (layerPlainProductionCellListing targets oldClass eligible) row).val * factor)
  have powers := layer_plain_pruned_cell_power_product targets oldClass eligible
    (fun cell => (layerPlainPrunedVector total targets oldClass eligible row cell).val)
    (layer_plain_pruned_vector_zero total targets oldClass eligible row)
  rw [← layer_plain_production_cell_listing_map targets oldClass eligible] at powers
  simp only [layer_plain_pruned_vector_at] at powers
  exact powers

/-- A full row outside the program's reduced alphabet has coefficient
zero before any signed cancellation or continuation evaluation. -/
theorem layer_plain_four_row_nonzero_support (total targets : Nat) (oldClass eligible : Bool)
    (row : NumericPopulationRow total layerOutgoingCellClasses)
    (nonzero : layerPlainFourRowCoefficient total targets oldClass eligible row ≠ 0) :
    LayerPlainFourRowSupport targets oldClass eligible row := by
  intro cell absent
  by_cases zero : (row.val cell).val = 0
  · exact zero
  · have positive : 0 < (row.val cell).val := by omega
    have cellZero : layerNumericPlainCellCoefficient targets oldClass eligible cell = 0 := by
      apply Classical.byContradiction
      intro allowed
      exact absent ((layer_plain_production_cells_support targets oldClass eligible cell).mpr allowed)
    have factor : layerNumericPlainCellCoefficient targets oldClass eligible cell ^ (row.val cell).val = 0 := by
      rw [cellZero]
      exact Nat.zero_pow (by omega)
    have powers : (layerOutgoingCellClasses.elements.map (fun item =>
        layerNumericPlainCellCoefficient targets oldClass eligible item ^ (row.val item).val)).prod = 0 :=
      list_product_zero_member (List.mem_map.mpr ⟨cell, layerOutgoingCellClasses.complete cell, factor⟩)
    apply False.elim
    apply nonzero
    unfold layerPlainFourRowCoefficient
    rw [powers, Nat.mul_zero]

/-- Equality of the complete weighted composition sums. The continuation
may depend arbitrarily on every full cell count; only zero padding is
performed. -/
theorem layer_plain_pruned_row_weighted_sum (total targets : Nat) (oldClass eligible : Bool)
    (value : NumericPopulationVector total (Bool × Bool) → Int) :
    ((numericPopulationRowListing total layerOutgoingCellClasses).elements.map (fun row =>
      (layerPlainFourRowCoefficient total targets oldClass eligible row : Int) * value row.val)).sum =
    ((numericPopulationRowListing total (layerPlainProductionCellListing targets oldClass eligible)).elements.map (fun row =>
      (layerPlainPrunedRowCoefficient total targets oldClass eligible row : Int) *
        value (layerPlainPrunedVector total targets oldClass eligible row))).sum := by
  classical
  let source := numericPopulationRowListing total (layerPlainProductionCellListing targets oldClass eligible)
  let target := subtypeListing (numericPopulationRowListing total layerOutgoingCellClasses)
    (LayerPlainFourRowSupport targets oldClass eligible)
  let fullWeight := fun row : NumericPopulationRow total layerOutgoingCellClasses =>
    (layerPlainFourRowCoefficient total targets oldClass eligible row : Int) * value row.val
  have restricted :
      (target.elements.map (fun row => fullWeight row.val)).sum =
        ((numericPopulationRowListing total layerOutgoingCellClasses).elements.map fullWeight).sum := by
    rw [weighted_subtype_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro row _
    by_cases support : LayerPlainFourRowSupport targets oldClass eligible row
    · rw [if_pos support]
    · rw [if_neg support]
      have zero : layerPlainFourRowCoefficient total targets oldClass eligible row = 0 := by
        apply Classical.byContradiction
        intro nonzero
        exact support (layer_plain_four_row_nonzero_support total targets oldClass eligible row nonzero)
      simp only [fullWeight, zero, Int.natCast_zero, Int.zero_mul]
  have reindexed := weighted_sum_relabel_integer source target
    (layerPlainPrunedRowLabels total targets oldClass eligible)
    (fun row => (layerPlainPrunedRowCoefficient total targets oldClass eligible row : Int) *
      value (layerPlainPrunedVector total targets oldClass eligible row))
    (fun row => fullWeight row.val) (by
      intro row
      dsimp only [fullWeight, layerPlainPrunedRowLabels]
      rw [layer_plain_pruned_row_coefficient]
      rfl)
  exact restricted.symm.trans reindexed.symm

/-- The executable weak-composition list has the same weight as the
numeric row compiler, in the exact production cell order. -/
theorem layer_plain_pruned_composition_weighted_sum (total targets : Nat) (oldClass eligible : Bool)
    (value : NumericPopulationVector total (Bool × Bool) → Int) :
    ((numericPopulationRowListing total layerOutgoingCellClasses).elements.map (fun row =>
      (layerPlainFourRowCoefficient total targets oldClass eligible row : Int) * value row.val)).sum =
    ((numericCompositionRowListing total (layerPlainProductionCellListing targets oldClass eligible)).elements.map
      (fun parts =>
        let row := numericCompositionPopulation total (layerPlainProductionCellListing targets oldClass eligible) parts
        (layerPlainPrunedRowCoefficient total targets oldClass eligible row : Int) *
          value (layerPlainPrunedVector total targets oldClass eligible row))).sum := by
  rw [layer_plain_pruned_row_weighted_sum]
  simp only [numericPopulationRowListing, List.map_map]
  rfl

theorem layer_plain_pruned_composition_coefficient (total targets : Nat) (oldClass eligible : Bool)
    (parts : NumericCompositionRow total (layerPlainProductionCellListing targets oldClass eligible)) :
    layerPlainPrunedRowCoefficient total targets oldClass eligible
      (numericCompositionPopulation total (layerPlainProductionCellListing targets oldClass eligible) parts) =
      numericSequentialMultinomial total parts.val *
        ((layerPlainProductionCellListing targets oldClass eligible).elements.map (fun cell =>
          layerNumericPlainCellCoefficient targets oldClass eligible cell.val ^
            ((numericCompositionPopulation total (layerPlainProductionCellListing targets oldClass eligible) parts).val cell).val)).prod := by
  unfold layerPlainPrunedRowCoefficient
  rw [numeric_composition_population_inverse]

end ReducibleFlow.Formal

