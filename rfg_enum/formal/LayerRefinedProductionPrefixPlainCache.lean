module
public import LayerRefinedProductionActualPlainReturnStatus

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

attribute [local irreducible] layerPlainReturnStatus

theorem layer_refined_production_prefix_plain_older (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache) (positive : Bool) :
    layerPlainPhysicalPopulation (layerPlainCountStateOfPlan frees plan value) .older positive =
      layerRefinedProductionPlainCounts cache.olderPhysical positive := by
  rw [layer_refined_production_plain_physical_population]
  have masks : (fun source : {source // LayerRefinedProductionCohortSource plan .older source} =>
      layerDegreePositiveBit (value.degree source.val) = positive) =
      (fun source => ((layerRefinedProductionTrackedSourceTag value source.val).fst != 0) = positive) := by
    funext source
    rw [layer_refined_production_degree_bit_native]
    rfl
  rw [masks]
  exact layer_refined_production_actual_source_plain_counts _ _ _ rep.olderPhysical positive

theorem layer_refined_production_prefix_plain_previous (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache) :
    layerPlainPhysicalPopulation (layerPlainCountStateOfPlan frees plan value) .previous false =
      cache.previousPhysical :=
  (layer_refined_production_plain_zero_cohort_population frees plan value .previous
    (fun source previous => (rep.previousZero source previous.2).1)).trans rep.previousPhysical.symm

theorem layer_refined_production_prefix_plain_unplaced (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache) :
    layerPlainPhysicalPopulation (layerPlainCountStateOfPlan frees plan value) .unplaced false =
      cache.unplacedPhysical :=
  (layer_refined_production_plain_zero_cohort_population frees plan value .unplaced
    (fun source unplaced => (idle source
      (Or.inl ((layer_placement_cohort_unplaced plan (.inr source)).mp unplaced.2))).1)).trans rep.unplacedPhysical.symm

/-- Exact six-field plain projection of the refined literal prefix
representation. Exact older degrees and shot flags are erased only
after their physical populations have been counted correctly. -/
theorem layer_refined_production_prefix_plain_cache (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache) :
    layerRefinedProductionCachePlain cache =
      layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value) := by
  apply layer_plain_cache_data_ext
  · funext cone
    exact rep.previousCones cone
  · funext cone
    exact rep.olderCones cone
  · exact (layer_refined_production_prefix_plain_previous frees plan value cache rep).symm
  · funext positive
    exact (layer_refined_production_prefix_plain_older frees plan value cache rep positive).symm
  · exact (layer_refined_production_prefix_plain_unplaced frees plan value idle cache rep).symm
  · change cache.returnStatus = layerPlainReturnStatus (layerPlainCountStateOfPlan frees plan value)
    exact rep.returnStatus.trans
      (layer_refined_production_plain_literal_return_status frees plan value idle).symm

/-- The numeric plain support guard follows from the actual prefix
zero-counter invariants, not from a globally zero-degree assumption. -/
theorem layer_refined_production_prefix_plain_population_guard (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache) :
    LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan value).populations := by
  intro tag positive forbidden
  obtain ⟨source, same⟩ := finite_tag_positive_fiber_witness frees
    (layerFreeCohortValueTag plan (fun item => layerDegreePositiveBit (value.degree item))) tag positive
  have cohort := congrArg (fun output : LayerPlainMergedSourceTag => output.fst.fst) same
  have marker := congrArg (fun output : LayerPlainMergedSourceTag => output.fst.snd) same
  have bit := congrArg (fun output : LayerPlainMergedSourceTag => output.snd) same
  have zero : value.degree source = 0 := by
    rcases forbidden with unplaced | previous | virtual
    · exact (idle source (Or.inl
        ((layer_placement_cohort_unplaced plan (.inr source)).mp (cohort.trans unplaced)))).1
    · exact (rep.previousZero source (cohort.trans previous)).1
    · have marked : plan.ret = some source := of_decide_eq_true (marker.trans virtual)
      exact (idle source (Or.inr marked)).1
  change layerDegreePositiveBit (value.degree source) = tag.snd at bit
  rw [zero] at bit
  exact bit.symm

end ReducibleFlow.Formal

