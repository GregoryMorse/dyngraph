module
public import LayerPlainProductionIdentityRows

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

/-- A zero-population composition is unique, independently of its
technology alphabet or coefficient values. -/
theorem layer_plain_pruned_zero_unique (targets : Nat) (oldClass eligible : Bool)
    (row : LayerPlainPrunedRow 0 targets oldClass eligible) :
    row = layerPlainPrunedRowFallback 0 targets oldClass eligible := by
  apply Subtype.ext
  funext cell
  apply Fin.ext
  have first := (row.val cell).isLt
  have second := ((layerPlainPrunedRowFallback 0 targets oldClass eligible).val cell).isLt
  omega

theorem layer_plain_pruned_idle_cell (cell : LayerPlainProductionCell 0 false false) :
    cell = layerPlainProductionFirstCell 0 false false := by
  apply Subtype.ext
  have member := (layer_plain_production_cells_support 0 false false cell.val).mpr cell.property
  simpa [layerPlainProductionCells, layerPlainProductionFirstCell] using member

/-- The arity-one idle alphabet has exactly one correct-total row. -/
theorem layer_plain_pruned_idle_unique (total : Nat)
    (row : LayerPlainPrunedRow total 0 false false) :
    row = layerPlainPrunedRowFallback total 0 false false := by
  have totalRow := row.property
  change (row.val (layerPlainProductionFirstCell 0 false false)).val + 0 = total at totalRow
  apply Subtype.ext
  funext cell
  rw [layer_plain_pruned_idle_cell cell]
  apply Fin.ext
  simpa [layerPlainPrunedRowFallback] using totalRow

theorem layer_plain_pruned_deterministic_unique (total targets : Nat)
    (oldClass eligible : Bool) (idle : targets = 0 ∧ oldClass = false ∧ eligible = false)
    (row : LayerPlainPrunedRow total targets oldClass eligible) :
    row = layerPlainPrunedRowFallback total targets oldClass eligible := by
  rcases idle with ⟨zero, oldZero, noReturn⟩
  subst targets
  subst oldClass
  subst eligible
  exact layer_plain_pruned_idle_unique total row

theorem layer_plain_pruned_zero_coefficient (targets : Nat) (oldClass eligible : Bool)
    (row : LayerPlainPrunedRow 0 targets oldClass eligible) :
    layerPlainPrunedRowCoefficient 0 targets oldClass eligible row = 1 := by
  rw [← layer_plain_pruned_row_coefficient]
  simp [layerPlainFourRowCoefficient, layerPlainPrunedRowExtend,
    numericColorPopulationCoefficient, layerOutgoingCellClasses, productListing, listProduct,
    boolListing, Factorial]

theorem layer_plain_pruned_idle_vector (total : Nat)
    (row : LayerPlainPrunedRow total 0 false false) (cell : Bool × Bool) :
    (layerPlainPrunedVector total 0 false false row cell).val = layerPlainIdentityCounts total cell := by
  rw [layer_plain_pruned_idle_unique total row]
  by_cases same : cell = (false, false)
  · subst cell
    simp [layerPlainPrunedVector, layerPlainProductionCells, layerPlainPrunedRowFallback,
      layerPlainProductionFirstCell, layerPlainIdentityCounts]
  · simp [layerPlainPrunedVector, layerPlainProductionCells, same, layerPlainIdentityCounts]

theorem layer_plain_pruned_idle_coefficient (total : Nat)
    (row : LayerPlainPrunedRow total 0 false false) :
    layerPlainPrunedRowCoefficient total 0 false false row = 1 := by
  rw [← layer_plain_pruned_row_coefficient]
  simp [layerPlainFourRowCoefficient, layerPlainPrunedRowExtend,
    layer_plain_pruned_idle_vector, layerPlainIdentityCounts,
    numericColorPopulationCoefficient, layerOutgoingCellClasses, productListing, listProduct,
    boolListing, layerNumericPlainCellCoefficient, Factorial]
  exact Nat.div_self (factorial_positive total)

theorem layer_plain_pruned_deterministic_coefficient (total targets : Nat)
    (oldClass eligible : Bool) (idle : targets = 0 ∧ oldClass = false ∧ eligible = false)
    (row : LayerPlainPrunedRow total targets oldClass eligible) :
    layerPlainPrunedRowCoefficient total targets oldClass eligible row = 1 := by
  rcases idle with ⟨zero, oldZero, noReturn⟩
  subst targets
  subst oldClass
  subst eligible
  exact layer_plain_pruned_idle_coefficient total row

theorem layer_plain_pruned_zero_unique_of_zero (total targets : Nat) (oldClass eligible : Bool)
    (zero : total = 0) (row : LayerPlainPrunedRow total targets oldClass eligible) :
    row = layerPlainPrunedRowFallback total targets oldClass eligible := by
  subst total
  exact layer_plain_pruned_zero_unique targets oldClass eligible row

theorem layer_plain_pruned_zero_coefficient_of_zero (total targets : Nat) (oldClass eligible : Bool)
    (zero : total = 0) (row : LayerPlainPrunedRow total targets oldClass eligible) :
    layerPlainPrunedRowCoefficient total targets oldClass eligible row = 1 := by
  subst total
  exact layer_plain_pruned_zero_coefficient targets oldClass eligible row

/-- Every omitted source fiber is literally a singleton in the
composition-only compiler. No nonzero-weight premise is needed. -/
theorem layer_plain_pruned_inactive_unique (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (guard : LayerNumericPlainSourceGuard populations)
    (tag : LayerPlainSourceTag) (inactive : layerPlainProductionActiveTag tag = false)
    (row : LayerPlainPrunedRow (populations tag)
      (layerNumericCohortSourceData summary tag.fst).fst tag.snd.fst
      (layerNumericCohortSourceData summary tag.fst).snd) :
    row = layerPlainPrunedRowFallback (populations tag)
      (layerNumericCohortSourceData summary tag.fst).fst tag.snd.fst
      (layerNumericCohortSourceData summary tag.fst).snd := by
  by_cases zero : populations tag = 0
  · exact layer_plain_pruned_zero_unique_of_zero _ _ _ _ zero row
  · rcases layer_plain_inactive_source_cases tag inactive with idle | selected
    · have data := layer_plain_idle_source_data summary tag idle
      have oldZero := guard.2 tag (by omega) idle
      exact layer_plain_pruned_deterministic_unique _ _ _ _
        ⟨congrArg Prod.fst data, oldZero, congrArg Prod.snd data⟩ row
    · have impossible := layer_plain_selected_placed_population_zero populations guard tag selected.1 selected.2
      exact False.elim (zero impossible)

theorem layer_plain_pruned_inactive_coefficient (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (guard : LayerNumericPlainSourceGuard populations)
    (tag : LayerPlainSourceTag) (inactive : layerPlainProductionActiveTag tag = false)
    (row : LayerPlainPrunedRow (populations tag)
      (layerNumericCohortSourceData summary tag.fst).fst tag.snd.fst
      (layerNumericCohortSourceData summary tag.fst).snd) :
    layerPlainPrunedRowCoefficient (populations tag)
      (layerNumericCohortSourceData summary tag.fst).fst tag.snd.fst
      (layerNumericCohortSourceData summary tag.fst).snd row = 1 := by
  by_cases zero : populations tag = 0
  · exact layer_plain_pruned_zero_coefficient_of_zero _ _ _ _ zero row
  · rcases layer_plain_inactive_source_cases tag inactive with idle | selected
    · have data := layer_plain_idle_source_data summary tag idle
      have oldZero := guard.2 tag (by omega) idle
      exact layer_plain_pruned_deterministic_coefficient _ _ _ _
        ⟨congrArg Prod.fst data, oldZero, congrArg Prod.snd data⟩ row
    · have impossible := layer_plain_selected_placed_population_zero populations guard tag selected.1 selected.2
      exact False.elim (zero impossible)

end ReducibleFlow.Formal

