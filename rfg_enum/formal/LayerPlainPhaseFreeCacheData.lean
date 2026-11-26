module
public import LayerPlainProductionBoundaryGuards
public import LayerPlainConeCacheData

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- Phase is no longer a cache field: it is recovered from the production
initial-state predicate. Virtual-return cohorts are still retained until
their separate forgetful quotient is proved. -/
structure LayerPlainPhaseFreeCacheData (C : Type u) where
  focus : C → Option C
  cohorts : C → LayerPlacementCohort
  populations : LayerPlainMergedSourceTag → Nat

def layerPlainPhaseFreeCacheData (state : LayerPlainCountState C) : LayerPlainPhaseFreeCacheData C where
  focus := state.focus
  cohorts := layerPlainCountConeCohort state
  populations := state.populations

theorem layer_plain_equal_phase_free_first (first second : LayerPlainCountState C)
    (same : layerPlainPhaseFreeCacheData first = layerPlainPhaseFreeCacheData second) :
    LayerPlainProductionFirst first ↔ LayerPlainProductionFirst second := by
  have cohorts : layerPlainCountConeCohort first = layerPlainCountConeCohort second :=
    congrArg LayerPlainPhaseFreeCacheData.cohorts same
  have populations : first.populations = second.populations :=
    congrArg LayerPlainPhaseFreeCacheData.populations same
  simp only [LayerPlainProductionFirst, layerPlainPhysicalCohortCount, layerPlainPhysicalPopulation,
    layerPlainReturnStatus, layerPlainVirtualCount, layerPlainVirtualCohortCount, cohorts, populations]
  exact Iff.rfl

theorem layer_plain_equal_phase_free_depth_zero (first second : LayerPlainCountState C)
    (firstGuard : LayerNumericPlainPopulationGuard first.populations)
    (secondGuard : LayerNumericPlainPopulationGuard second.populations)
    (firstOccupied : LayerPlainCountOccupied first) (secondOccupied : LayerPlainCountOccupied second)
    (same : layerPlainPhaseFreeCacheData first = layerPlainPhaseFreeCacheData second) :
    first.depth = 0 ↔ second.depth = 0 :=
  ((layer_plain_production_first_iff first firstGuard firstOccupied).symm.trans
    (layer_plain_equal_phase_free_first first second same)).trans
      (layer_plain_production_first_iff second secondGuard secondOccupied)

theorem layer_plain_equal_phase_free_old_cache (first second : LayerPlainCountState C)
    (firstGuard : LayerNumericPlainPopulationGuard first.populations)
    (secondGuard : LayerNumericPlainPopulationGuard second.populations)
    (firstOccupied : LayerPlainCountOccupied first) (secondOccupied : LayerPlainCountOccupied second)
    (same : layerPlainPhaseFreeCacheData first = layerPlainPhaseFreeCacheData second) :
    layerPlainConeCacheData first = layerPlainConeCacheData second := by
  have focus : first.focus = second.focus := congrArg LayerPlainPhaseFreeCacheData.focus same
  have cohorts : layerPlainCountConeCohort first = layerPlainCountConeCohort second :=
    congrArg LayerPlainPhaseFreeCacheData.cohorts same
  have populations : first.populations = second.populations :=
    congrArg LayerPlainPhaseFreeCacheData.populations same
  have phase := layer_plain_equal_phase_free_depth_zero first second firstGuard secondGuard
    firstOccupied secondOccupied same
  have initial : decide (first.depth = 0) = decide (second.depth = 0) :=
    Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using phase)
  unfold layerPlainConeCacheData
  rw [focus, initial, cohorts, populations]

theorem layer_plain_equal_phase_free_normal_forms [DecidableEq C] (cones : FiniteListing C)
    (first second : LayerPlainCountState C)
    (firstGuard : LayerNumericPlainPopulationGuard first.populations)
    (secondGuard : LayerNumericPlainPopulationGuard second.populations)
    (firstOccupied : LayerPlainCountOccupied first) (secondOccupied : LayerPlainCountOccupied second)
    (same : layerPlainPhaseFreeCacheData first = layerPlainPhaseFreeCacheData second) :
    layerPlainConeNormalizedState cones first = layerPlainConeNormalizedState cones second :=
  layer_plain_equal_cache_normal_forms cones first second
    (layer_plain_equal_phase_free_old_cache first second firstGuard secondGuard firstOccupied secondOccupied same)

/-- Every bounded keyed future is preserved after removing phase and all
historical cone ranks from a supported, nonempty-layer-reachable cache. -/
theorem layer_plain_equal_phase_free_future [DecidableEq C] (cones : FiniteListing C)
    (first second : LayerPlainCountState C)
    (firstGuard : LayerNumericPlainPopulationGuard first.populations)
    (secondGuard : LayerNumericPlainPopulationGuard second.populations)
    (firstOccupied : LayerPlainCountOccupied first) (secondOccupied : LayerPlainCountOccupied second)
    (same : layerPlainPhaseFreeCacheData first = layerPlainPhaseFreeCacheData second)
    (layers : Nat) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones (layerPlainCountFreeListing first) layers
      (layerPlainCountPlan first) (layerPlainCountValues first) key =
    layerFuturePlainTable cones (layerPlainCountFreeListing second) layers
      (layerPlainCountPlan second) (layerPlainCountValues second) key :=
  layer_plain_equal_cache_future cones first second
    (layer_plain_equal_phase_free_old_cache first second firstGuard secondGuard firstOccupied secondOccupied same) layers key

theorem layer_plain_equal_phase_free_complete_evaluation [DecidableEq C] (cones : FiniteListing C)
    (first second : LayerPlainCountState C)
    (firstGuard : LayerNumericPlainPopulationGuard first.populations)
    (secondGuard : LayerNumericPlainPopulationGuard second.populations)
    (firstOccupied : LayerPlainCountOccupied first) (secondOccupied : LayerPlainCountOccupied second)
    (same : layerPlainPhaseFreeCacheData first = layerPlainPhaseFreeCacheData second)
    (key : Nat × Nat × Bool) :
    layerFuturePlainEvaluation cones (layerPlainCountFreeListing first)
      (layerPlainCountPlan first) (layerPlainCountValues first) key =
    layerFuturePlainEvaluation cones (layerPlainCountFreeListing second)
      (layerPlainCountPlan second) (layerPlainCountValues second) key :=
  layer_plain_equal_cache_complete_evaluation cones first second
    (layer_plain_equal_phase_free_old_cache first second firstGuard secondGuard firstOccupied secondOccupied same) key

end ReducibleFlow.Formal

