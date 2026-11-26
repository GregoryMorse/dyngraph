module
public import LayerPlainProductionInputTransport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

def layerPlainProductionActiveRowCount (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (rows : LayerPlainProductionActiveRows summary populations)
    (tag : LayerPlainSourceTag) (cell : Bool × Bool) : Nat :=
  if active : layerPlainProductionActiveTag tag = true then
    (layerPlainPrunedVector (populations tag) (layerNumericCohortSourceData summary tag.fst).fst
      tag.snd.fst (layerNumericCohortSourceData summary tag.fst).snd (rows ⟨tag, active⟩) cell).val
  else 0

theorem layer_plain_active_row_count_at (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (rows : LayerPlainProductionActiveRows summary populations)
    (tag : LayerPlainProductionActiveSource) (cell : Bool × Bool) :
    layerPlainProductionActiveRowCount summary populations rows tag.val cell =
      (layerPlainPrunedVector (populations tag.val) (layerNumericCohortSourceData summary tag.val.fst).fst
        tag.val.snd.fst (layerNumericCohortSourceData summary tag.val.fst).snd (rows tag) cell).val := by
  simp only [layerPlainProductionActiveRowCount, dif_pos tag.property]

/-- All output coordinates of the physical class merge use exactly
these four source tags. Joint row choices are not marginalized away. -/
theorem layer_plain_placed_outputs_congr (first second : LayerPlainSourceTag → Bool × Bool → Nat)
    (same : ∀ tag : LayerPlainProductionActiveSource, ∀ cell, first tag.val cell = second tag.val cell) :
    layerPlainProductionOlderCounts first = layerPlainProductionOlderCounts second ∧
      layerPlainProductionPlacedReturnIncrement first = layerPlainProductionPlacedReturnIncrement second := by
  have previousZero := same (layerPlainProductionPreviousSource false)
  have previousOne := same (layerPlainProductionPreviousSource true)
  have olderZero := same (layerPlainProductionOlderSource false)
  have olderOne := same (layerPlainProductionOlderSource true)
  dsimp only [layerPlainProductionPreviousSource, layerPlainProductionOlderSource]
    at previousZero previousOne olderZero olderOne
  constructor
  · funext positive
    unfold layerPlainProductionOlderCounts
    rw [previousZero (positive, false), previousZero (positive, true),
      previousOne (positive, false), previousOne (positive, true),
      olderZero (positive, false), olderZero (positive, true),
      olderOne (positive, false), olderOne (positive, true)]
  · unfold layerPlainProductionPlacedReturnIncrement
    rw [previousZero (false, true), previousZero (true, true),
      previousOne (false, true), previousOne (true, true),
      olderZero (false, true), olderZero (true, true),
      olderOne (false, true), olderOne (true, true)]

theorem layer_plain_active_population_outputs (summary : LayerPlainRegimeSummary)
    (first second : LayerPlainSourceTag → Nat)
    (same : ∀ tag : LayerPlainProductionActiveSource, first tag.val = second tag.val)
    (rows : LayerPlainProductionActiveRows summary first) :
    layerPlainProductionOlderCounts (layerPlainProductionActiveRowCount summary first rows) =
        layerPlainProductionOlderCounts (layerPlainProductionActiveRowCount summary second
          ((layerPlainProductionActivePopulationLabels summary first second same).forward rows)) ∧
      layerPlainProductionPlacedReturnIncrement (layerPlainProductionActiveRowCount summary first rows) =
        layerPlainProductionPlacedReturnIncrement (layerPlainProductionActiveRowCount summary second
          ((layerPlainProductionActivePopulationLabels summary first second same).forward rows)) := by
  apply layer_plain_placed_outputs_congr
  intro tag cell
  rw [layer_plain_active_row_count_at, layer_plain_active_row_count_at]
  exact layer_plain_active_population_count summary first second same rows tag cell

theorem layer_plain_cache_previous_row_count (cache : LayerPlainProductionCacheData C)
    (summary : LayerPlainRegimeSummary)
    (rows : LayerPlainProductionActiveRows summary (layerPlainProductionCacheActivePopulation cache))
    (positive : Bool) (cell : Bool × Bool) :
    layerPlainProductionActiveRowCount summary (layerPlainProductionCacheActivePopulation cache)
      rows (layerPlainProductionPreviousSource positive).val cell =
        layerPlainProductionClassRowCount (fun bit => if bit then 0 else cache.previousPhysical)
          summary.previousTargets summary.previousReturn
          (layerPlainProductionCacheActiveToBoth cache summary rows).fst positive cell := by
  rw [layer_plain_active_row_count_at]
  rfl

theorem layer_plain_cache_older_row_count (cache : LayerPlainProductionCacheData C)
    (summary : LayerPlainRegimeSummary)
    (rows : LayerPlainProductionActiveRows summary (layerPlainProductionCacheActivePopulation cache))
    (positive : Bool) (cell : Bool × Bool) :
    layerPlainProductionActiveRowCount summary (layerPlainProductionCacheActivePopulation cache)
      rows (layerPlainProductionOlderSource positive).val cell =
        layerPlainProductionClassRowCount cache.olderPhysical summary.olderTargets summary.olderReturn
          (layerPlainProductionCacheActiveToBoth cache summary rows).snd positive cell := by
  rw [layer_plain_active_row_count_at]
  rfl

theorem layer_plain_cache_both_output_coordinates (cache : LayerPlainProductionCacheData C)
    (summary : LayerPlainRegimeSummary)
    (rows : LayerPlainProductionActiveRows summary (layerPlainProductionCacheActivePopulation cache)) :
    layerPlainProductionOlderCounts
      (layerPlainProductionActiveRowCount summary (layerPlainProductionCacheActivePopulation cache) rows) =
        (fun positive =>
          layerPlainProductionClassOutput (fun bit => if bit then 0 else cache.previousPhysical)
            summary.previousTargets summary.previousReturn (layerPlainProductionCacheActiveToBoth cache summary rows).fst positive +
          layerPlainProductionClassOutput cache.olderPhysical summary.olderTargets summary.olderReturn
            (layerPlainProductionCacheActiveToBoth cache summary rows).snd positive) ∧
      layerPlainProductionPlacedReturnIncrement
        (layerPlainProductionActiveRowCount summary (layerPlainProductionCacheActivePopulation cache) rows) =
          layerPlainProductionClassReturnIncrement (fun bit => if bit then 0 else cache.previousPhysical)
            summary.previousTargets summary.previousReturn (layerPlainProductionCacheActiveToBoth cache summary rows).fst +
          layerPlainProductionClassReturnIncrement cache.olderPhysical summary.olderTargets summary.olderReturn
            (layerPlainProductionCacheActiveToBoth cache summary rows).snd := by
  have previousZero := layer_plain_cache_previous_row_count cache summary rows false
  have previousOne := layer_plain_cache_previous_row_count cache summary rows true
  have olderZero := layer_plain_cache_older_row_count cache summary rows false
  have olderOne := layer_plain_cache_older_row_count cache summary rows true
  dsimp only [layerPlainProductionPreviousSource, layerPlainProductionOlderSource]
    at previousZero previousOne olderZero olderOne
  constructor
  · funext positive
    unfold layerPlainProductionOlderCounts
    rw [previousZero (positive, false), previousZero (positive, true),
      previousOne (positive, false), previousOne (positive, true),
      olderZero (positive, false), olderZero (positive, true),
      olderOne (positive, false), olderOne (positive, true)]
    simp only [layerPlainProductionClassOutput, Nat.add_assoc]
  · unfold layerPlainProductionPlacedReturnIncrement
    rw [previousZero (false, true), previousZero (true, true),
      previousOne (false, true), previousOne (true, true),
      olderZero (false, true), olderZero (true, true),
      olderOne (false, true), olderOne (true, true)]
    simp only [layerPlainProductionClassReturnIncrement, Nat.add_assoc]

theorem layer_plain_cache_both_output_key (cache : LayerPlainProductionCacheData C)
    (summary : LayerPlainRegimeSummary)
    (rows : LayerPlainProductionActiveRows summary (layerPlainProductionCacheActivePopulation cache)) :
    layerPlainProductionCacheBothOutputKey cache summary (layerPlainProductionCacheActiveToBoth cache summary rows) =
      (layerPlainProductionClassList (layerPlainProductionOlderCounts
        (layerPlainProductionActiveRowCount summary (layerPlainProductionCacheActivePopulation cache) rows)),
        layerPlainProductionPlacedReturnIncrement
          (layerPlainProductionActiveRowCount summary (layerPlainProductionCacheActivePopulation cache) rows)) := by
  have coordinates := layer_plain_cache_both_output_coordinates cache summary rows
  unfold layerPlainProductionCacheBothOutputKey layerPlainProductionClassOutputKey
  rw [layer_plain_production_both_class_key_vectors]
  rw [← coordinates.1, ← coordinates.2]

def layerPlainProductionActiveFullCounts (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (rows : LayerPlainProductionActiveRows summary populations) :
    LayerPlainSourceTag → Bool × Bool → Nat := fun tag cell =>
  ((layerPlainPrunedMatrixExtend summary populations
    (layerPlainProductionActiveRowsExtend summary populations rows) tag).val cell).val

theorem layer_plain_active_full_count_at (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (rows : LayerPlainProductionActiveRows summary populations)
    (tag : LayerPlainProductionActiveSource) (cell : Bool × Bool) :
    layerPlainProductionActiveFullCounts summary populations rows tag.val cell =
      layerPlainProductionActiveRowCount summary populations rows tag.val cell := by
  change (layerPlainPrunedVector (populations tag.val) (layerNumericCohortSourceData summary tag.val.fst).fst
    tag.val.snd.fst (layerNumericCohortSourceData summary tag.val.fst).snd
    ((layerPlainProductionActiveRowsExtend summary populations rows) tag.val) cell).val = _
  simp only [layerPlainProductionActiveRowsExtend, layerPlainProductionActiveRowCount, dif_pos tag.property]

theorem layer_plain_active_full_outputs (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (rows : LayerPlainProductionActiveRows summary populations) :
    layerPlainProductionOlderCounts (layerPlainProductionActiveFullCounts summary populations rows) =
        layerPlainProductionOlderCounts (layerPlainProductionActiveRowCount summary populations rows) ∧
      layerPlainProductionPlacedReturnIncrement (layerPlainProductionActiveFullCounts summary populations rows) =
        layerPlainProductionPlacedReturnIncrement (layerPlainProductionActiveRowCount summary populations rows) :=
  layer_plain_placed_outputs_congr _ _ (layer_plain_active_full_count_at summary populations rows)

/-- The output key of the cache compiler is literally the actual
merged physical successor class list and placed-source return increment. -/
theorem layer_plain_actual_cache_both_output_key (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations)
    (summary : LayerPlainRegimeSummary)
    (rows : LayerPlainProductionActiveRows summary (layerPlainRawPopulation frees plan selected.val old)) :
    layerPlainProductionCacheBothOutputKey
      (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)) summary
      (layerPlainProductionCacheActiveToBoth
        (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)) summary
        ((layerPlainProductionActualCacheRowLabels frees plan selected old valid guard summary).forward rows)) =
      (layerPlainProductionClassList (layerPlainProductionOlderCounts
        (layerPlainProductionActiveFullCounts summary (layerPlainRawPopulation frees plan selected.val old) rows)),
        layerPlainProductionPlacedReturnIncrement
          (layerPlainProductionActiveFullCounts summary (layerPlainRawPopulation frees plan selected.val old) rows)) := by
  rw [layer_plain_cache_both_output_key]
  have full := layer_plain_active_full_outputs summary (layerPlainRawPopulation frees plan selected.val old) rows
  have transported := layer_plain_active_population_outputs summary
    (layerPlainRawPopulation frees plan selected.val old)
    (layerPlainProductionCacheActivePopulation (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)))
    (layer_plain_production_active_cache_population frees plan selected old valid guard) rows
  apply Prod.ext
  · exact congrArg layerPlainProductionClassList (transported.1.symm.trans full.1.symm)
  · exact transported.2.symm.trans full.2.symm

end ReducibleFlow.Formal

