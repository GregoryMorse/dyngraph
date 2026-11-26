module
public import LayerPlainProductionCanonicalPopulations

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- A state is constructed by arithmetic and bounded DAG-rank iteration
from the cache alone. No state representative or vertex matching is
chosen to produce these data. -/
def layerPlainProductionCanonicalState [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) :
    LayerPlainCountState C where
  focus := focus
  acyclic := acyclic
  depth := layerPlainProductionCanonicalDepth cones cache
  conePosition := layerPlainProductionCanonicalConePosition cones focus cache
  coneBounded := layer_plain_cache_canonical_cone_bounded cones focus acyclic cache
  coneEarlier := layer_plain_cache_canonical_cone_earlier cones focus acyclic cache valid
  populations := layerPlainProductionCanonicalPopulation cache
  cohortSupport := layer_plain_cache_canonical_population_support cones cache
  returnBound := layer_plain_cache_canonical_return_bound cache

theorem layer_plain_canonical_state_cone_cohort [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) (c : C) :
    layerPlainCountConeCohort (layerPlainProductionCanonicalState cones focus acyclic cache valid) c =
      layerPlainProductionCanonicalCohort cache c :=
  layer_plain_cache_canonical_cone_cohort cones focus acyclic cache c

theorem layer_plain_canonical_state_population_guard [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) :
    LayerNumericPlainPopulationGuard (layerPlainProductionCanonicalState cones focus acyclic cache valid).populations :=
  layer_plain_cache_canonical_population_guard cache

/-- The canonical virtual-return placement also closes the newest-node
guard when the latest node was the return rather than a physical free. -/
theorem layer_plain_canonical_state_occupied [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) :
    LayerPlainCountOccupied (layerPlainProductionCanonicalState cones focus acyclic cache valid) := by
  rcases valid.occupied with first | ⟨c, previous⟩ | physical | returned
  · exact Or.inl ((layer_plain_cache_canonical_depth_initial cones cache).mpr first)
  · exact Or.inr (Or.inl ⟨c, (layer_plain_canonical_state_cone_cohort cones focus acyclic cache valid c).trans
      ((layer_plain_cache_canonical_previous focus cache valid c).mpr previous)⟩)
  · exact Or.inr (Or.inr ⟨((.previous, false), false), rfl, physical⟩)
  · apply Or.inr
    apply Or.inr
    refine ⟨((.previous, true), false), rfl, ?_⟩
    change 0 < layerPlainProductionCanonicalPopulation cache ((.previous, true), false)
    simp [layerPlainProductionCanonicalPopulation, returned]

/-- Every one of the six cache components is recovered exactly. -/
theorem layer_plain_canonical_state_cache_exact [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) :
    layerPlainProductionCacheData (layerPlainProductionCanonicalState cones focus acyclic cache valid) = cache := by
  apply layer_plain_production_cache_data_ext
  · funext c
    apply Bool.eq_iff_iff.mpr
    change decide (layerPlainCountConeCohort (layerPlainProductionCanonicalState cones focus acyclic cache valid) c =
      .previous) = true ↔ cache.previousCones c = true
    rw [decide_eq_true_eq, layer_plain_canonical_state_cone_cohort, layer_plain_cache_canonical_previous focus cache valid c]
  · funext c
    apply Bool.eq_iff_iff.mpr
    change decide (layerPlainCountConeCohort (layerPlainProductionCanonicalState cones focus acyclic cache valid) c =
      .older) = true ↔ cache.olderCones c = true
    rw [decide_eq_true_eq, layer_plain_canonical_state_cone_cohort, layer_plain_cache_canonical_older cache c]
  · rfl
  · funext positive
    rfl
  · rfl
  · dsimp only [layerPlainProductionCacheData, layerPlainReturnStatus, layerPlainVirtualCount,
      layerPlainVirtualCohortCount, layerPlainProductionCanonicalState]
    exact layer_plain_cache_canonical_return_status cache valid.returnBound

/-- Canonicalization from a real guarded occupied state preserves every
bounded plain future. The constructor is uniform; only this proof of
value equality uses the previously established finite-fiber matching. -/
theorem layer_plain_actual_canonical_cache_future [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (occupied : LayerPlainCountOccupied state) (layers : Nat) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones (layerPlainCountFreeListing state) layers (layerPlainCountPlan state)
      (layerPlainCountValues state) key =
      let canonical := layerPlainProductionCanonicalState cones state.focus state.acyclic
        (layerPlainProductionCacheData state) (layer_plain_actual_cache_valid state guard occupied)
      layerFuturePlainTable cones (layerPlainCountFreeListing canonical) layers
        (layerPlainCountPlan canonical) (layerPlainCountValues canonical) key := by
  let cache := layerPlainProductionCacheData state
  let valid := layer_plain_actual_cache_valid state guard occupied
  let canonical := layerPlainProductionCanonicalState cones state.focus state.acyclic cache valid
  exact layer_plain_production_cache_future cones state canonical guard
    (layer_plain_canonical_state_population_guard cones state.focus state.acyclic cache valid) occupied
    (layer_plain_canonical_state_occupied cones state.focus state.acyclic cache valid) (fun _ => rfl)
    (layer_plain_canonical_state_cache_exact cones state.focus state.acyclic cache valid).symm layers key

theorem layer_plain_actual_canonical_complete_evaluation [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (occupied : LayerPlainCountOccupied state) (key : Nat × Nat × Bool) :
    layerFuturePlainEvaluation cones (layerPlainCountFreeListing state) (layerPlainCountPlan state)
      (layerPlainCountValues state) key =
      let canonical := layerPlainProductionCanonicalState cones state.focus state.acyclic
        (layerPlainProductionCacheData state) (layer_plain_actual_cache_valid state guard occupied)
      layerFuturePlainEvaluation cones (layerPlainCountFreeListing canonical)
        (layerPlainCountPlan canonical) (layerPlainCountValues canonical) key := by
  let cache := layerPlainProductionCacheData state
  let valid := layer_plain_actual_cache_valid state guard occupied
  let canonical := layerPlainProductionCanonicalState cones state.focus state.acyclic cache valid
  exact layer_plain_production_cache_complete_evaluation cones state canonical guard
    (layer_plain_canonical_state_population_guard cones state.focus state.acyclic cache valid) occupied
    (layer_plain_canonical_state_occupied cones state.focus state.acyclic cache valid) (fun _ => rfl)
    (layer_plain_canonical_state_cache_exact cones state.focus state.acyclic cache valid).symm key

end ReducibleFlow.Formal

