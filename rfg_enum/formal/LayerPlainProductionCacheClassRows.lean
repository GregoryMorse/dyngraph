module
public import LayerPlainProductionClassCompiler

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

def layerPlainProductionPreviousSource (positive : Bool) : LayerPlainProductionActiveSource :=
  ⟨((.previous, false), (positive, false)), by cases positive <;> rfl⟩

def layerPlainProductionOlderSource (positive : Bool) : LayerPlainProductionActiveSource :=
  ⟨((.older, false), (positive, false)), by cases positive <;> rfl⟩

theorem layer_plain_active_source_listing_elements :
    layerPlainProductionActiveSourceListing.elements =
      [layerPlainProductionPreviousSource false, layerPlainProductionPreviousSource true,
       layerPlainProductionOlderSource false, layerPlainProductionOlderSource true] := rfl

abbrev LayerPlainProductionCacheBothRows (cache : LayerPlainProductionCacheData C)
    (summary : LayerPlainRegimeSummary) :=
  LayerPlainProductionBothRows (fun positive => if positive then 0 else cache.previousPhysical)
    cache.olderPhysical summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn

def layerPlainProductionCacheActiveToBoth (cache : LayerPlainProductionCacheData C)
    (summary : LayerPlainRegimeSummary)
    (rows : LayerPlainProductionActiveRows summary (layerPlainProductionCacheActivePopulation cache)) :
    LayerPlainProductionCacheBothRows cache summary :=
  (fun positive => rows (layerPlainProductionPreviousSource positive),
    fun positive => rows (layerPlainProductionOlderSource positive))

def layerPlainProductionCacheBothToActive (cache : LayerPlainProductionCacheData C)
    (summary : LayerPlainRegimeSummary) (rows : LayerPlainProductionCacheBothRows cache summary) :
    LayerPlainProductionActiveRows summary (layerPlainProductionCacheActivePopulation cache) := by
  intro tag
  rcases tag with ⟨⟨⟨cohort, marked⟩, ⟨positive, selected⟩⟩, active⟩
  cases cohort <;> cases marked <;> cases selected <;> simp [layerPlainProductionActiveTag] at active
  · exact rows.fst positive
  · exact rows.snd positive

theorem layer_plain_cache_active_both_inverse (cache : LayerPlainProductionCacheData C)
    (summary : LayerPlainRegimeSummary)
    (rows : LayerPlainProductionActiveRows summary (layerPlainProductionCacheActivePopulation cache)) :
    layerPlainProductionCacheBothToActive cache summary
      (layerPlainProductionCacheActiveToBoth cache summary rows) = rows := by
  funext tag
  rcases tag with ⟨⟨⟨cohort, marked⟩, ⟨positive, selected⟩⟩, active⟩
  cases cohort <;> cases marked <;> cases selected <;> simp [layerPlainProductionActiveTag] at active
  · rfl
  · rfl

theorem layer_plain_cache_both_active_inverse (cache : LayerPlainProductionCacheData C)
    (summary : LayerPlainRegimeSummary) (rows : LayerPlainProductionCacheBothRows cache summary) :
    layerPlainProductionCacheActiveToBoth cache summary
      (layerPlainProductionCacheBothToActive cache summary rows) = rows := by
  apply Prod.ext
  · funext positive
    cases positive <;> rfl
  · funext positive
    cases positive <;> rfl

def layerPlainProductionCacheBothLabels (cache : LayerPlainProductionCacheData C)
    (summary : LayerPlainRegimeSummary) :
    LabelIso (LayerPlainProductionActiveRows summary (layerPlainProductionCacheActivePopulation cache))
      (LayerPlainProductionCacheBothRows cache summary) where
  forward := layerPlainProductionCacheActiveToBoth cache summary
  backward := layerPlainProductionCacheBothToActive cache summary
  left_inverse := layer_plain_cache_active_both_inverse cache summary
  right_inverse := layer_plain_cache_both_active_inverse cache summary

theorem layer_plain_cache_both_coefficient (cache : LayerPlainProductionCacheData C)
    (summary : LayerPlainRegimeSummary)
    (rows : LayerPlainProductionActiveRows summary (layerPlainProductionCacheActivePopulation cache)) :
    layerPlainProductionActiveRowsCoefficient summary (layerPlainProductionCacheActivePopulation cache) rows =
      layerPlainProductionClassCoefficient (fun positive => if positive then 0 else cache.previousPhysical)
        summary.previousTargets summary.previousReturn (layerPlainProductionCacheActiveToBoth cache summary rows).fst *
      layerPlainProductionClassCoefficient cache.olderPhysical summary.olderTargets summary.olderReturn
        (layerPlainProductionCacheActiveToBoth cache summary rows).snd := by
  rw [layerPlainProductionActiveRowsCoefficient, layer_plain_active_source_listing_elements]
  simp [boolListing, layerPlainProductionClassCoefficient,
    layerPlainProductionCacheActiveToBoth, layerPlainProductionPreviousSource,
    layerPlainProductionOlderSource, layerPlainProductionCacheActivePopulation,
    layerNumericCohortSourceData, Nat.mul_assoc]

/-- The two independent _cls loops enumerate exactly the four physical
composition fibers and have their literal product weight. -/
theorem layer_plain_cache_both_weighted_sum (cache : LayerPlainProductionCacheData C)
    (summary : LayerPlainRegimeSummary) (value : LayerPlainProductionCacheBothRows cache summary → Int) :
    ((layerPlainProductionActiveRowsListing summary (layerPlainProductionCacheActivePopulation cache)).elements.map
      (fun rows =>
        (layerPlainProductionActiveRowsCoefficient summary (layerPlainProductionCacheActivePopulation cache) rows : Int) *
          value (layerPlainProductionCacheActiveToBoth cache summary rows))).sum =
      ((layerPlainProductionBothRowsListing (fun positive => if positive then 0 else cache.previousPhysical)
        cache.olderPhysical summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn).elements.map
          (fun rows =>
            ((layerPlainProductionClassCoefficient (fun positive => if positive then 0 else cache.previousPhysical)
              summary.previousTargets summary.previousReturn rows.fst *
              layerPlainProductionClassCoefficient cache.olderPhysical summary.olderTargets summary.olderReturn rows.snd : Nat) : Int) *
                value rows)).sum := by
  exact weighted_sum_relabel_integer
    (layerPlainProductionActiveRowsListing summary (layerPlainProductionCacheActivePopulation cache))
    (layerPlainProductionBothRowsListing (fun positive => if positive then 0 else cache.previousPhysical)
      cache.olderPhysical summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn)
    (layerPlainProductionCacheBothLabels cache summary) _ _ (by
      intro rows
      rw [layer_plain_cache_both_coefficient]
      rfl)

def layerPlainProductionCacheBothOutputKey (cache : LayerPlainProductionCacheData C)
    (summary : LayerPlainRegimeSummary) (rows : LayerPlainProductionCacheBothRows cache summary) :
    LayerPlainProductionClassKey :=
  layerPlainProductionBothClassKey
    (layerPlainProductionClassOutputKey (fun positive => if positive then 0 else cache.previousPhysical)
      summary.previousTargets summary.previousReturn rows.fst)
    (layerPlainProductionClassOutputKey cache.olderPhysical summary.olderTargets summary.olderReturn rows.snd)

/-- Coalescing by merged physical classes and return-shot increment is
exact for every continuation, not only point lookups. -/
theorem layer_plain_cache_both_table_observation (cache : LayerPlainProductionCacheData C)
    (summary : LayerPlainRegimeSummary) (observe : LayerPlainProductionClassKey → Int) :
    ((layerPlainProductionActiveRowsListing summary (layerPlainProductionCacheActivePopulation cache)).elements.map
      (fun rows =>
        (layerPlainProductionActiveRowsCoefficient summary (layerPlainProductionCacheActivePopulation cache) rows : Int) *
          observe (layerPlainProductionCacheBothOutputKey cache summary
            (layerPlainProductionCacheActiveToBoth cache summary rows)))).sum =
      weightedTableObservation (layerPlainProductionBothCacheTable cache summary) observe := by
  have reindexed := layer_plain_cache_both_weighted_sum cache summary
    (fun rows => observe (layerPlainProductionCacheBothOutputKey cache summary rows))
  exact reindexed.trans (layer_plain_production_both_table_observation
    (fun positive => if positive then 0 else cache.previousPhysical) cache.olderPhysical
    summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn observe).symm

end ReducibleFlow.Formal

