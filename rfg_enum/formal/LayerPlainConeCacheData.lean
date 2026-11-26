module
public import LayerPlainConeRankNormalization
public import LayerPlainCountNumericalSuccessor

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- Absolute ranks and nonzero depths do not occur in these cache data.
Phase is retained until the production boundary predicate is proved. -/
structure LayerPlainConeCacheData (C : Type u) where
  focus : C → Option C
  initial : Bool
  cohorts : C → LayerPlacementCohort
  populations : LayerPlainMergedSourceTag → Nat

def layerPlainConeCacheData (state : LayerPlainCountState C) : LayerPlainConeCacheData C where
  focus := state.focus
  initial := decide (state.depth = 0)
  cohorts := layerPlainCountConeCohort state
  populations := state.populations

theorem layer_plain_equal_cache_normal_forms [DecidableEq C] (cones : FiniteListing C)
    (first second : LayerPlainCountState C)
    (same : layerPlainConeCacheData first = layerPlainConeCacheData second) :
    layerPlainConeNormalizedState cones first = layerPlainConeNormalizedState cones second := by
  have focus : first.focus = second.focus := congrArg LayerPlainConeCacheData.focus same
  have cohorts : layerPlainCountConeCohort first = layerPlainCountConeCohort second :=
    congrArg LayerPlainConeCacheData.cohorts same
  have populations : first.populations = second.populations := congrArg LayerPlainConeCacheData.populations same
  have phaseBool : decide (first.depth = 0) = decide (second.depth = 0) :=
    congrArg LayerPlainConeCacheData.initial same
  have phase : first.depth = 0 ↔ second.depth = 0 := by
    simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp phaseBool
  have depths : layerPlainNormalizedDepth cones first = layerPlainNormalizedDepth cones second := by
    by_cases initial : first.depth = 0
    · simp [layerPlainNormalizedDepth, initial, phase.mp initial]
    · have noninitial : second.depth ≠ 0 := fun zero => initial (phase.mpr zero)
      simp [layerPlainNormalizedDepth, initial, noninitial]
  apply layer_plain_count_state_ext
  · exact focus
  · exact depths
  · funext c
    change layerPlainNormalizedConePosition cones first c = layerPlainNormalizedConePosition cones second c
    unfold layerPlainNormalizedConePosition
    rw [cohorts, focus, depths]
  · exact populations

/-- Equal count/cohort cache data preserve every bounded keyed future,
not just a scalar count or a selected test instance. -/
theorem layer_plain_equal_cache_future [DecidableEq C] (cones : FiniteListing C)
    (first second : LayerPlainCountState C)
    (same : layerPlainConeCacheData first = layerPlainConeCacheData second)
    (layers : Nat) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones (layerPlainCountFreeListing first) layers
      (layerPlainCountPlan first) (layerPlainCountValues first) key =
    layerFuturePlainTable cones (layerPlainCountFreeListing second) layers
      (layerPlainCountPlan second) (layerPlainCountValues second) key := by
  calc
    _ = layerFuturePlainTable cones (layerPlainCountFreeListing (layerPlainConeNormalizedState cones first)) layers
        (layerPlainCountPlan (layerPlainConeNormalizedState cones first))
        (layerPlainCountValues (layerPlainConeNormalizedState cones first)) key :=
      layer_plain_normalized_future_lookup cones first layers key
    _ = layerFuturePlainTable cones (layerPlainCountFreeListing (layerPlainConeNormalizedState cones second)) layers
        (layerPlainCountPlan (layerPlainConeNormalizedState cones second))
        (layerPlainCountValues (layerPlainConeNormalizedState cones second)) key :=
      congrArg (fun state : LayerPlainCountState C => layerFuturePlainTable cones (layerPlainCountFreeListing state)
        layers (layerPlainCountPlan state) (layerPlainCountValues state) key)
        (layer_plain_equal_cache_normal_forms cones first second same)
    _ = _ := (layer_plain_normalized_future_lookup cones second layers key).symm

theorem layer_plain_equal_cache_complete_evaluation [DecidableEq C] (cones : FiniteListing C)
    (first second : LayerPlainCountState C)
    (same : layerPlainConeCacheData first = layerPlainConeCacheData second)
    (key : Nat × Nat × Bool) :
    layerFuturePlainEvaluation cones (layerPlainCountFreeListing first)
      (layerPlainCountPlan first) (layerPlainCountValues first) key =
    layerFuturePlainEvaluation cones (layerPlainCountFreeListing second)
      (layerPlainCountPlan second) (layerPlainCountValues second) key := by
  calc
    _ = layerFuturePlainEvaluation cones (layerPlainCountFreeListing (layerPlainConeNormalizedState cones first))
        (layerPlainCountPlan (layerPlainConeNormalizedState cones first))
        (layerPlainCountValues (layerPlainConeNormalizedState cones first)) key :=
      layer_plain_normalized_complete_evaluation cones first key
    _ = layerFuturePlainEvaluation cones (layerPlainCountFreeListing (layerPlainConeNormalizedState cones second))
        (layerPlainCountPlan (layerPlainConeNormalizedState cones second))
        (layerPlainCountValues (layerPlainConeNormalizedState cones second)) key :=
      congrArg (fun state : LayerPlainCountState C => layerFuturePlainEvaluation cones (layerPlainCountFreeListing state)
        (layerPlainCountPlan state) (layerPlainCountValues state) key)
        (layer_plain_equal_cache_normal_forms cones first second same)
    _ = _ := (layer_plain_normalized_complete_evaluation cones second key).symm

end ReducibleFlow.Formal


