module
public import LayerPlainProductionCanonicalState

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

def LayerPlainProductionCacheTerminal (cache : LayerPlainProductionCacheData C) : Prop :=
  (∀ c, cache.previousCones c = true ∨ cache.olderCones c = true) ∧
    cache.unplacedPhysical = 0 ∧ cache.returnStatus ≠ 1

def layerPlainProductionCacheTerminalCheck (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : Bool :=
  cones.elements.all (fun c => cache.previousCones c || cache.olderCones c) &&
    decide (cache.unplacedPhysical = 0 ∧ cache.returnStatus ≠ 1)

theorem layer_plain_cache_terminal_check_iff (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) :
    layerPlainProductionCacheTerminalCheck cones cache = true ↔ LayerPlainProductionCacheTerminal cache := by
  simp only [layerPlainProductionCacheTerminalCheck, LayerPlainProductionCacheTerminal,
    Bool.and_eq_true, layer_plain_production_all_true, Bool.or_eq_true, decide_eq_true_eq]

theorem layer_plain_actual_cache_placed (state : LayerPlainCountState C) (c : C) :
    (layerPlainProductionCacheData state).previousCones c = true ∨
      (layerPlainProductionCacheData state).olderCones c = true ↔
        layerPlainCountConeCohort state c ≠ .unplaced := by
  cases cohort : layerPlainCountConeCohort state c <;> simp [layerPlainProductionCacheData, cohort]

theorem layer_plain_actual_cache_terminal (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) :
    LayerPlainProductionCacheTerminal (layerPlainProductionCacheData state) ↔ LayerPlainProductionTerminal state := by
  unfold LayerPlainProductionCacheTerminal LayerPlainProductionTerminal
  dsimp only [layerPlainProductionCacheData]
  constructor
  · rintro ⟨cones, unplaced, returns⟩
    refine ⟨fun c => (layer_plain_actual_cache_placed state c).mp (cones c), ?_, returns⟩
    unfold layerPlainPhysicalCohortCount
    rw [unplaced, layer_plain_guard_physical_unplaced_positive_zero state guard]
  · rintro ⟨cones, unplaced, returns⟩
    refine ⟨fun c => (layer_plain_actual_cache_placed state c).mpr (cones c), ?_, returns⟩
    unfold layerPlainPhysicalCohortCount at unplaced
    omega

theorem layer_plain_canonical_cache_first [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) :
    LayerPlainProductionFirst (layerPlainProductionCanonicalState cones focus acyclic cache valid) ↔
      LayerPlainProductionCacheFirst cache := by
  have first := layer_plain_actual_cache_first (layerPlainProductionCanonicalState cones focus acyclic cache valid)
    (layer_plain_canonical_state_population_guard cones focus acyclic cache valid)
  rw [layer_plain_canonical_state_cache_exact] at first
  exact first.symm

theorem layer_plain_canonical_cache_terminal [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) :
    LayerPlainProductionTerminal (layerPlainProductionCanonicalState cones focus acyclic cache valid) ↔
      LayerPlainProductionCacheTerminal cache := by
  have terminal := layer_plain_actual_cache_terminal (layerPlainProductionCanonicalState cones focus acyclic cache valid)
    (layer_plain_canonical_state_population_guard cones focus acyclic cache valid)
  rw [layer_plain_canonical_state_cache_exact] at terminal
  exact terminal.symm

/-- Cache-only mathematical specification. The state constructor is
executable, but this reference table still enumerates semantic futures;
it is not the fast terminating production implementation. -/
noncomputable def layerPlainProductionCacheFutureSpec [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (layers : Nat) (key : Nat × Nat × Bool) : Int :=
  let canonical := layerPlainProductionCanonicalState cones focus acyclic cache valid
  layerFuturePlainTable cones (layerPlainCountFreeListing canonical) layers
    (layerPlainCountPlan canonical) (layerPlainCountValues canonical) key

noncomputable def layerPlainProductionCacheCompleteSpec [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (key : Nat × Nat × Bool) : Int :=
  let canonical := layerPlainProductionCanonicalState cones focus acyclic cache valid
  layerFuturePlainEvaluation cones (layerPlainCountFreeListing canonical)
    (layerPlainCountPlan canonical) (layerPlainCountValues canonical) key

theorem layer_plain_actual_cache_future_spec [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (occupied : LayerPlainCountOccupied state) (layers : Nat) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones (layerPlainCountFreeListing state) layers
      (layerPlainCountPlan state) (layerPlainCountValues state) key =
        layerPlainProductionCacheFutureSpec cones state.focus state.acyclic
          (layerPlainProductionCacheData state) (layer_plain_actual_cache_valid state guard occupied) layers key :=
  layer_plain_actual_canonical_cache_future cones state guard occupied layers key

theorem layer_plain_actual_cache_complete_spec [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (occupied : LayerPlainCountOccupied state) (key : Nat × Nat × Bool) :
    layerFuturePlainEvaluation cones (layerPlainCountFreeListing state)
      (layerPlainCountPlan state) (layerPlainCountValues state) key =
        layerPlainProductionCacheCompleteSpec cones state.focus state.acyclic
          (layerPlainProductionCacheData state) (layer_plain_actual_cache_valid state guard occupied) key :=
  layer_plain_actual_canonical_complete_evaluation cones state guard occupied key

end ReducibleFlow.Formal

