module
public import LayerPlainReducedPopulations
public import LayerPlainProductionBoundaryGuards

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- Six data components corresponding to the plain production cache.
Focus is fixed externally by the evaluator. The previous physical
class has only degree bit zero; older physical classes retain both bits. -/
structure LayerPlainProductionCacheData (C : Type u) where
  previousCones : C → Bool
  olderCones : C → Bool
  previousPhysical : Nat
  olderPhysical : Bool → Nat
  unplacedPhysical : Nat
  returnStatus : Nat

def layerPlainProductionCacheData (state : LayerPlainCountState C) : LayerPlainProductionCacheData C where
  previousCones c := decide (layerPlainCountConeCohort state c = .previous)
  olderCones c := decide (layerPlainCountConeCohort state c = .older)
  previousPhysical := layerPlainPhysicalPopulation state .previous false
  olderPhysical := layerPlainPhysicalPopulation state .older
  unplacedPhysical := layerPlainPhysicalPopulation state .unplaced false
  returnStatus := layerPlainReturnStatus state

theorem layer_plain_production_cache_cone_cohorts (first second : LayerPlainCountState C)
    (same : layerPlainProductionCacheData first = layerPlainProductionCacheData second) :
    layerPlainCountConeCohort first = layerPlainCountConeCohort second := by
  funext c
  have previous := congrFun (congrArg LayerPlainProductionCacheData.previousCones same) c
  have older := congrFun (congrArg LayerPlainProductionCacheData.olderCones same) c
  change decide (layerPlainCountConeCohort first c = .previous) =
    decide (layerPlainCountConeCohort second c = .previous) at previous
  change decide (layerPlainCountConeCohort first c = .older) =
    decide (layerPlainCountConeCohort second c = .older) at older
  cases firstCohort : layerPlainCountConeCohort first c <;>
    cases secondCohort : layerPlainCountConeCohort second c <;> simp_all

theorem layer_plain_production_cache_physical_populations (first second : LayerPlainCountState C)
    (firstGuard : LayerNumericPlainPopulationGuard first.populations)
    (secondGuard : LayerNumericPlainPopulationGuard second.populations)
    (same : layerPlainProductionCacheData first = layerPlainProductionCacheData second)
    (cohort : LayerPlacementCohort) (bit : Bool) :
    layerPlainPhysicalPopulation first cohort bit = layerPlainPhysicalPopulation second cohort bit := by
  cases cohort with
  | unplaced =>
    cases bit with
    | false => exact congrArg LayerPlainProductionCacheData.unplacedPhysical same
    | true => rw [layer_plain_guard_physical_unplaced_positive_zero first firstGuard,
        layer_plain_guard_physical_unplaced_positive_zero second secondGuard]
  | previous =>
    cases bit with
    | false => exact congrArg LayerPlainProductionCacheData.previousPhysical same
    | true => rw [layer_plain_guard_physical_previous_positive_zero first firstGuard,
        layer_plain_guard_physical_previous_positive_zero second secondGuard]
  | older => exact congrFun (congrArg LayerPlainProductionCacheData.olderPhysical same) bit

theorem layer_plain_production_cache_first_predicate (first second : LayerPlainCountState C)
    (firstGuard : LayerNumericPlainPopulationGuard first.populations)
    (secondGuard : LayerNumericPlainPopulationGuard second.populations)
    (same : layerPlainProductionCacheData first = layerPlainProductionCacheData second) :
    LayerPlainProductionFirst first ↔ LayerPlainProductionFirst second := by
  have cones := layer_plain_production_cache_cone_cohorts first second same
  have physical := layer_plain_production_cache_physical_populations first second firstGuard secondGuard same
  have returns := congrArg (@LayerPlainProductionCacheData.returnStatus C) same
  dsimp only [layerPlainProductionCacheData] at returns
  simp only [LayerPlainProductionFirst, layerPlainPhysicalCohortCount, cones, physical, returns]

theorem layer_plain_production_cache_phase (first second : LayerPlainCountState C)
    (firstGuard : LayerNumericPlainPopulationGuard first.populations)
    (secondGuard : LayerNumericPlainPopulationGuard second.populations)
    (firstOccupied : LayerPlainCountOccupied first) (secondOccupied : LayerPlainCountOccupied second)
    (same : layerPlainProductionCacheData first = layerPlainProductionCacheData second) :
    second.depth = 0 ↔ first.depth = 0 :=
  (((layer_plain_production_first_iff first firstGuard firstOccupied).symm.trans
    (layer_plain_production_cache_first_predicate first second firstGuard secondGuard same)).trans
      (layer_plain_production_first_iff second secondGuard secondOccupied)).symm

/-- Equal six-component caches determine exactly the collapsed free
populations, even if their marked previous/older counts differ. -/
theorem layer_plain_production_cache_reduced_populations (first second : LayerPlainCountState C)
    (firstGuard : LayerNumericPlainPopulationGuard first.populations)
    (secondGuard : LayerNumericPlainPopulationGuard second.populations)
    (same : layerPlainProductionCacheData first = layerPlainProductionCacheData second)
    (target : LayerPlainMergedSourceTag) :
    layerPlainReducedPopulation first target = layerPlainReducedPopulation second target := by
  have returns := congrArg (@LayerPlainProductionCacheData.returnStatus C) same
  dsimp only [layerPlainProductionCacheData] at returns
  rcases target with ⟨⟨cohort, marked⟩, bit⟩
  cases marked with
  | false =>
    rw [layer_plain_reduced_physical_population, layer_plain_reduced_physical_population]
    exact layer_plain_production_cache_physical_populations first second firstGuard secondGuard same cohort bit
  | true =>
    cases cohort with
    | unplaced =>
      rw [layer_plain_reduced_pending_population, layer_plain_reduced_pending_population]
      cases bit with
      | false =>
        change layerPlainVirtualCohortCount first .unplaced = layerPlainVirtualCohortCount second .unplaced
        rw [layer_plain_pending_population_from_status first firstGuard,
          layer_plain_pending_population_from_status second secondGuard, returns]
      | true =>
        rw [layer_plain_guard_virtual_positive_zero first firstGuard,
          layer_plain_guard_virtual_positive_zero second secondGuard]
    | previous => rw [layer_plain_reduced_previous_virtual_zero, layer_plain_reduced_previous_virtual_zero]
    | older =>
      rw [layer_plain_reduced_placed_population, layer_plain_reduced_placed_population]
      cases bit with
      | false =>
        change layerPlainVirtualCohortCount first .previous + layerPlainVirtualCohortCount first .older =
          layerPlainVirtualCohortCount second .previous + layerPlainVirtualCohortCount second .older
        rw [layer_plain_placed_population_from_status first firstGuard,
          layer_plain_placed_population_from_status second secondGuard, returns]
      | true =>
        rw [layer_plain_guard_virtual_positive_zero first firstGuard .previous,
          layer_plain_guard_virtual_positive_zero first firstGuard .older,
          layer_plain_guard_virtual_positive_zero second secondGuard .previous,
          layer_plain_guard_virtual_positive_zero second secondGuard .older]

end ReducibleFlow.Formal

