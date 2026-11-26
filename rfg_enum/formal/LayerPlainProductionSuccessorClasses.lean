module
public import LayerPlainPrunedNumericalStep
public import LayerPlainProductionCacheData

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

/-- The exact two-class merge performed by the plain _both_cls loop.
Virtual returns are excluded, and both previous and older physical
populations are merged into the new older population. -/
def layerPlainProductionOlderCounts (counts : LayerPlainSourceTag → Bool × Bool → Nat)
    (positive : Bool) : Nat :=
  counts ((.previous, false), (false, false)) (positive, false) +
    counts ((.previous, false), (false, false)) (positive, true) +
    counts ((.previous, false), (true, false)) (positive, false) +
    counts ((.previous, false), (true, false)) (positive, true) +
    counts ((.older, false), (false, false)) (positive, false) +
    counts ((.older, false), (false, false)) (positive, true) +
    counts ((.older, false), (true, false)) (positive, false) +
    counts ((.older, false), (true, false)) (positive, true)

theorem layer_plain_guarded_matrix_selected_placed_zero (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (counts : LayerPlainSourceTag → Bool × Bool → Nat)
    (guard : LayerNumericPlainSourceGuard populations)
    (supported : layerNumericPlainRawMatrixWeight summary populations counts ≠ 0)
    (cohort : LayerPlacementCohort) (placed : cohort ≠ .unplaced)
    (marked oldPositive : Bool) (cell : Bool × Bool) :
    counts ((cohort, marked), (oldPositive, true)) cell = 0 := by
  by_cases zero : counts ((cohort, marked), (oldPositive, true)) cell = 0
  · exact zero
  · have bound := layer_numeric_plain_matrix_count_population summary populations counts supported
      ((cohort, marked), (oldPositive, true)) cell
    have positive : 0 < populations ((cohort, marked), (oldPositive, true)) := by omega
    exact False.elim (placed (guard.1 _ positive rfl))

theorem layer_plain_guarded_matrix_idle_old_positive_zero (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (counts : LayerPlainSourceTag → Bool × Bool → Nat)
    (guard : LayerNumericPlainSourceGuard populations)
    (supported : layerNumericPlainRawMatrixWeight summary populations counts ≠ 0)
    (cohort : LayerPlacementCohort) (marked selected : Bool)
    (idle : cohort = .unplaced ∨ marked = true) (cell : Bool × Bool) :
    counts ((cohort, marked), (true, selected)) cell = 0 := by
  by_cases zero : counts ((cohort, marked), (true, selected)) cell = 0
  · exact zero
  · have bound := layer_numeric_plain_matrix_count_population summary populations counts supported
      ((cohort, marked), (true, selected)) cell
    have positive : 0 < populations ((cohort, marked), (true, selected)) := by omega
    have impossible := guard.2 ((cohort, marked), (true, selected)) positive idle
    cases impossible

theorem layer_plain_guarded_matrix_idle_wrong_cell_zero (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (counts : LayerPlainSourceTag → Bool × Bool → Nat)
    (guard : LayerNumericPlainSourceGuard populations)
    (supported : layerNumericPlainRawMatrixWeight summary populations counts ≠ 0)
    (cohort : LayerPlacementCohort) (marked oldPositive selected : Bool)
    (idle : cohort = .unplaced ∨ marked = true) (cell : Bool × Bool)
    (different : cell ≠ (false, false)) :
    counts ((cohort, marked), (oldPositive, selected)) cell = 0 := by
  by_cases zero : counts ((cohort, marked), (oldPositive, selected)) cell = 0
  · exact zero
  · have positive : 0 < counts ((cohort, marked), (oldPositive, selected)) cell := by omega
    exact False.elim (different (layer_numeric_plain_guarded_cell summary populations counts
      guard supported ((cohort, marked), (oldPositive, selected)) cell positive idle))

/-- An idle/virtual class has exactly one supported row: all of its
population stays in the zero-emission, zero-return cell. -/
theorem layer_plain_guarded_matrix_idle_row (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (counts : LayerPlainSourceTag → Bool × Bool → Nat)
    (guard : LayerNumericPlainSourceGuard populations)
    (supported : layerNumericPlainRawMatrixWeight summary populations counts ≠ 0)
    (cohort : LayerPlacementCohort) (marked oldPositive selected : Bool)
    (idle : cohort = .unplaced ∨ marked = true) :
    counts ((cohort, marked), (oldPositive, selected)) (false, false) =
      populations ((cohort, marked), (oldPositive, selected)) := by
  have total := layer_numeric_plain_raw_weight_supported_rows summary populations counts supported
    ((cohort, marked), (oldPositive, selected))
  have wrong := layer_plain_guarded_matrix_idle_wrong_cell_zero summary populations counts guard supported
    cohort marked oldPositive selected idle
  simpa [layerOutgoingCellClasses, productListing, listProduct, boolListing,
    wrong (false, true) (by decide), wrong (true, false) (by decide),
    wrong (true, true) (by decide)] using total

theorem layer_plain_guarded_population_idle_positive_zero
    (populations : LayerPlainSourceTag → Nat) (guard : LayerNumericPlainSourceGuard populations)
    (cohort : LayerPlacementCohort) (marked selected : Bool)
    (idle : cohort = .unplaced ∨ marked = true) :
    populations ((cohort, marked), (true, selected)) = 0 := by
  by_cases zero : populations ((cohort, marked), (true, selected)) = 0
  · exact zero
  · have positive : 0 < populations ((cohort, marked), (true, selected)) := by omega
    have impossible := guard.2 ((cohort, marked), (true, selected)) positive idle
    cases impossible

theorem layer_plain_production_pushforward_previous (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (counts : LayerPlainSourceTag → Bool × Bool → Nat)
    (guard : LayerNumericPlainSourceGuard populations)
    (supported : layerNumericPlainRawMatrixWeight summary populations counts ≠ 0) (positive : Bool) :
    layerNumericPlainRawPopulationPushforward counts ((.previous, false), positive) =
      if positive then 0 else populations ((.unplaced, false), (false, true)) := by
  have selected := layer_plain_guarded_matrix_selected_placed_zero summary populations counts guard supported
  have idlePositive := layer_plain_guarded_matrix_idle_old_positive_zero summary populations counts guard supported
    .unplaced false true (Or.inl rfl)
  have idleWrong := layer_plain_guarded_matrix_idle_wrong_cell_zero summary populations counts guard supported
    .unplaced false false true (Or.inl rfl)
  have idleRow := layer_plain_guarded_matrix_idle_row summary populations counts guard supported
    .unplaced false false true (Or.inl rfl)
  cases positive <;> simp [layerNumericPlainRawPopulationPushforward, layerNumericPlainMergedSourceTag,
    layerPlainSourceTagListing, layerOutgoingCellClasses, productListing, listProduct, boolListing,
    layerPlacementCohortListing, selected .previous (by decide), selected .older (by decide), idlePositive,
    idleWrong (false, true) (by decide), idleWrong (true, false) (by decide),
    idleWrong (true, true) (by decide), idleRow]

theorem layer_plain_production_pushforward_unplaced (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (counts : LayerPlainSourceTag → Bool × Bool → Nat)
    (guard : LayerNumericPlainSourceGuard populations)
    (supported : layerNumericPlainRawMatrixWeight summary populations counts ≠ 0) (positive : Bool) :
    layerNumericPlainRawPopulationPushforward counts ((.unplaced, false), positive) =
      if positive then 0 else populations ((.unplaced, false), (false, false)) := by
  have idlePositive := layer_plain_guarded_matrix_idle_old_positive_zero summary populations counts guard supported
    .unplaced false false (Or.inl rfl)
  have idleWrong := layer_plain_guarded_matrix_idle_wrong_cell_zero summary populations counts guard supported
    .unplaced false false false (Or.inl rfl)
  have idleRow := layer_plain_guarded_matrix_idle_row summary populations counts guard supported
    .unplaced false false false (Or.inl rfl)
  cases positive <;> simp [layerNumericPlainRawPopulationPushforward, layerNumericPlainMergedSourceTag,
    layerPlainSourceTagListing, layerOutgoingCellClasses, productListing, listProduct, boolListing,
    layerPlacementCohortListing, idlePositive, idleWrong (false, true) (by decide),
    idleWrong (true, false) (by decide), idleWrong (true, true) (by decide), idleRow]

theorem layer_plain_production_pushforward_older
    (counts : LayerPlainSourceTag → Bool × Bool → Nat) (positive : Bool) :
    layerNumericPlainRawPopulationPushforward counts ((.older, false), positive) =
      layerPlainProductionOlderCounts counts positive := by
  cases positive <;> simp [layerNumericPlainRawPopulationPushforward, layerNumericPlainMergedSourceTag,
    layerPlainProductionOlderCounts, layerPlainSourceTagListing, layerOutgoingCellClasses,
    productListing, listProduct, boolListing, layerPlacementCohortListing, Nat.add_assoc]

/-- These are the actual supported numerical successor's physical
cache fields, not a separate transition model. -/
theorem layer_plain_supported_successor_physical_cache [DecidableEq F] (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old) (summary : LayerPlainRegimeSummary)
    (matrix : LayerPlainRawMatrix frees plan selected.val old)
    (supported : layerPlainRawMatrixWeight frees plan selected.val old summary matrix ≠ 0)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) :
    let child := layerPlainSupportedNumericalSuccessor frees plan selected old summary matrix supported chosen selectionMatch
    (layerPlainProductionCacheData child).previousPhysical =
        layerPlainRawPopulation frees plan selected.val old ((.unplaced, false), (false, true)) ∧
      (layerPlainProductionCacheData child).olderPhysical =
        layerPlainProductionOlderCounts (fun source cell => (matrix source cell).val) ∧
      (layerPlainProductionCacheData child).unplacedPhysical =
        layerPlainRawPopulation frees plan selected.val old ((.unplaced, false), (false, false)) := by
  have guard := layer_plain_actual_source_population_guard frees plan selected old valid
  have previous := layer_plain_production_pushforward_previous summary
    (layerPlainRawPopulation frees plan selected.val old) (fun source cell => (matrix source cell).val)
    guard supported false
  have older := fun positive => layer_plain_production_pushforward_older
    (fun source cell => (matrix source cell).val) positive
  have unplaced := layer_plain_production_pushforward_unplaced summary
    (layerPlainRawPopulation frees plan selected.val old) (fun source cell => (matrix source cell).val)
    guard supported false
  exact ⟨previous, funext older, unplaced⟩

end ReducibleFlow.Formal


