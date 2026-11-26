module
public import LayerPlainProductionCacheClassRows
public import DependentPiLabelTransport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

/-- A proved equality of population indices transports only erased
bounds; it makes no choice of a new composition or labeled realization. -/
def layerPlainPrunedPopulationLabels (first second targets : Nat) (oldClass eligible : Bool)
    (same : first = second) :
    LabelIso (LayerPlainPrunedRow first targets oldClass eligible)
      (LayerPlainPrunedRow second targets oldClass eligible) := by
  cases same
  exact ⟨id, id, fun _ => rfl, fun _ => rfl⟩

theorem layer_plain_pruned_population_weight (first second targets : Nat) (oldClass eligible : Bool)
    (same : first = second) (row : LayerPlainPrunedRow first targets oldClass eligible) :
    layerPlainPrunedRowCoefficient first targets oldClass eligible row =
      layerPlainPrunedRowCoefficient second targets oldClass eligible
        ((layerPlainPrunedPopulationLabels first second targets oldClass eligible same).forward row) := by
  cases same
  rfl

theorem layer_plain_pruned_population_count (first second targets : Nat) (oldClass eligible : Bool)
    (same : first = second) (row : LayerPlainPrunedRow first targets oldClass eligible) (cell : Bool × Bool) :
    (layerPlainPrunedVector first targets oldClass eligible row cell).val =
      (layerPlainPrunedVector second targets oldClass eligible
        ((layerPlainPrunedPopulationLabels first second targets oldClass eligible same).forward row) cell).val := by
  cases same
  rfl

def layerPlainProductionActivePopulationLabels (summary : LayerPlainRegimeSummary)
    (first second : LayerPlainSourceTag → Nat)
    (same : ∀ tag : LayerPlainProductionActiveSource, first tag.val = second tag.val) :
    LabelIso (LayerPlainProductionActiveRows summary first) (LayerPlainProductionActiveRows summary second) :=
  dependentPiFiberwiseLabels
    (fun tag : LayerPlainProductionActiveSource => LayerPlainPrunedRow (first tag.val)
      (layerNumericCohortSourceData summary tag.val.fst).fst tag.val.snd.fst
      (layerNumericCohortSourceData summary tag.val.fst).snd)
    (fun tag : LayerPlainProductionActiveSource => LayerPlainPrunedRow (second tag.val)
      (layerNumericCohortSourceData summary tag.val.fst).fst tag.val.snd.fst
      (layerNumericCohortSourceData summary tag.val.fst).snd)
    (fun tag => layerPlainPrunedPopulationLabels (first tag.val) (second tag.val)
      (layerNumericCohortSourceData summary tag.val.fst).fst tag.val.snd.fst
      (layerNumericCohortSourceData summary tag.val.fst).snd (same tag))

theorem layer_plain_active_population_weight (summary : LayerPlainRegimeSummary)
    (first second : LayerPlainSourceTag → Nat)
    (same : ∀ tag : LayerPlainProductionActiveSource, first tag.val = second tag.val)
    (rows : LayerPlainProductionActiveRows summary first) :
    layerPlainProductionActiveRowsCoefficient summary first rows =
      layerPlainProductionActiveRowsCoefficient summary second
        ((layerPlainProductionActivePopulationLabels summary first second same).forward rows) := by
  unfold layerPlainProductionActiveRowsCoefficient
  apply congrArg List.prod
  apply List.map_congr_left
  intro tag _
  exact layer_plain_pruned_population_weight _ _ _ _ _ (same tag) (rows tag)

theorem layer_plain_active_population_count (summary : LayerPlainRegimeSummary)
    (first second : LayerPlainSourceTag → Nat)
    (same : ∀ tag : LayerPlainProductionActiveSource, first tag.val = second tag.val)
    (rows : LayerPlainProductionActiveRows summary first)
    (tag : LayerPlainProductionActiveSource) (cell : Bool × Bool) :
    (layerPlainPrunedVector (first tag.val) (layerNumericCohortSourceData summary tag.val.fst).fst
      tag.val.snd.fst (layerNumericCohortSourceData summary tag.val.fst).snd (rows tag) cell).val =
      (layerPlainPrunedVector (second tag.val) (layerNumericCohortSourceData summary tag.val.fst).fst
        tag.val.snd.fst (layerNumericCohortSourceData summary tag.val.fst).snd
        (((layerPlainProductionActivePopulationLabels summary first second same).forward rows) tag) cell).val :=
  layer_plain_pruned_population_count _ _ _ _ _ (same tag) (rows tag) cell

/-- The population transport preserves complete weighted sums for any
joint continuation on the target row domain. -/
theorem layer_plain_active_population_weighted_sum (summary : LayerPlainRegimeSummary)
    (first second : LayerPlainSourceTag → Nat)
    (same : ∀ tag : LayerPlainProductionActiveSource, first tag.val = second tag.val)
    (value : LayerPlainProductionActiveRows summary second → Int) :
    ((layerPlainProductionActiveRowsListing summary first).elements.map (fun rows =>
      (layerPlainProductionActiveRowsCoefficient summary first rows : Int) *
        value ((layerPlainProductionActivePopulationLabels summary first second same).forward rows))).sum =
      ((layerPlainProductionActiveRowsListing summary second).elements.map (fun rows =>
        (layerPlainProductionActiveRowsCoefficient summary second rows : Int) * value rows)).sum := by
  exact weighted_sum_relabel_integer (layerPlainProductionActiveRowsListing summary first)
    (layerPlainProductionActiveRowsListing summary second)
    (layerPlainProductionActivePopulationLabels summary first second same) _ _ (by
      intro rows
      rw [layer_plain_active_population_weight])

noncomputable def layerPlainProductionActualCacheRowLabels (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations)
    (summary : LayerPlainRegimeSummary) :
    LabelIso (LayerPlainProductionActiveRows summary (layerPlainRawPopulation frees plan selected.val old))
      (LayerPlainProductionActiveRows summary
        (layerPlainProductionCacheActivePopulation (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)))) :=
  layerPlainProductionActivePopulationLabels summary (layerPlainRawPopulation frees plan selected.val old)
    (layerPlainProductionCacheActivePopulation (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)))
    (layer_plain_production_active_cache_population frees plan selected old valid guard)

theorem layer_plain_actual_active_cache_weighted_sum (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations)
    (summary : LayerPlainRegimeSummary)
    (value : LayerPlainProductionActiveRows summary
      (layerPlainProductionCacheActivePopulation (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old))) → Int) :
    ((layerPlainProductionActiveRowsListing summary (layerPlainRawPopulation frees plan selected.val old)).elements.map
      (fun rows =>
        (layerPlainProductionActiveRowsCoefficient summary (layerPlainRawPopulation frees plan selected.val old) rows : Int) *
          value ((layerPlainProductionActualCacheRowLabels frees plan selected old valid guard summary).forward rows))).sum =
      ((layerPlainProductionActiveRowsListing summary
        (layerPlainProductionCacheActivePopulation (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)))).elements.map
          (fun rows =>
            (layerPlainProductionActiveRowsCoefficient summary
              (layerPlainProductionCacheActivePopulation (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old))) rows : Int) *
                value rows)).sum :=
  layer_plain_active_population_weighted_sum summary (layerPlainRawPopulation frees plan selected.val old)
    (layerPlainProductionCacheActivePopulation (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)))
    (layer_plain_production_active_cache_population frees plan selected old valid guard) value

/-- Literal actual physical rows now feed the cache-only joint class
table. This is an exact weighted transition bridge, not a trace check. -/
theorem layer_plain_actual_both_cache_table_observation (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations)
    (summary : LayerPlainRegimeSummary) (observe : LayerPlainProductionClassKey → Int) :
    ((layerPlainProductionActiveRowsListing summary (layerPlainRawPopulation frees plan selected.val old)).elements.map
      (fun rows =>
        (layerPlainProductionActiveRowsCoefficient summary (layerPlainRawPopulation frees plan selected.val old) rows : Int) *
          observe (layerPlainProductionCacheBothOutputKey
            (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)) summary
            (layerPlainProductionCacheActiveToBoth
              (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)) summary
              ((layerPlainProductionActualCacheRowLabels frees plan selected old valid guard summary).forward rows))))).sum =
      weightedTableObservation
        (layerPlainProductionBothCacheTable (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)) summary)
        observe := by
  have reindexed := layer_plain_actual_active_cache_weighted_sum frees plan selected old valid guard summary
    (fun rows => observe (layerPlainProductionCacheBothOutputKey
      (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)) summary
      (layerPlainProductionCacheActiveToBoth
        (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)) summary rows)))
  exact reindexed.trans (layer_plain_cache_both_table_observation _ summary observe)

end ReducibleFlow.Formal

