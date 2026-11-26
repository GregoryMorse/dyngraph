module
public import LayerPlainProductionInitialCache
public import LayerPlainProductionCacheOutputSpecification

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

open Classical

/-- Pure cache-only first-layer transition and relative output-key shift.
The return contributes to the root direct count, not the physical budget. -/
def layerPlainProductionInitialTransition (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) :
    LayerPlainProductionCacheData C × (Nat × Nat × Bool) :=
  (layerPlainProductionCacheNext cache chosen fresh (fun _ => 0) pickedReturn,
    (layerPlainProductionSelectedSize cones chosen fresh pickedReturn, 0, pickedReturn))

theorem layer_plain_initial_actual_key (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (first : state.depth = 0) (selected : LayerNextSelection (layerPlainCountPlan state)) :
    layerTrackedPlainKey (layerPlainCountFreeListing state)
      (layerPlainProductionInitialActualValue cones state selected) =
        ((layerNextTargetListing cones (layerPlainCountFreeListing state) selected.val).elements.length, 0,
          layerSelectionReturnBit (layerPlainCountPlan state) selected.val) := by
  have values := layer_plain_initial_root_values cones state guard first selected
  dsimp only at values
  unfold layerTrackedPlainKey layerTrackedReturnIndegree
  change ((layerPlainProductionInitialActualValue cones state selected).direct,
    ((layerPlainCountFreeListing state).elements.map
      (layerPlainProductionInitialActualValue cones state selected).returnShots).sum,
    decide ((layerPlainProductionInitialActualValue cones state selected).returnDirect ≠ 0)) = _
  have direct : (layerPlainProductionInitialActualValue cones state selected).direct =
      (layerNextTargetListing cones (layerPlainCountFreeListing state) selected.val).elements.length := values.1
  have returned : (layerPlainProductionInitialActualValue cones state selected).returnDirect =
      bitValue (layerSelectionReturnBit (layerPlainCountPlan state) selected.val) := values.2.1
  rw [direct, returned]
  have shots : (layerPlainProductionInitialActualValue cones state selected).returnShots = fun _ => 0 :=
    funext values.2.2.2
  rw [shots, sum_map_zero_weights]
  cases layerSelectionReturnBit (layerPlainCountPlan state) selected.val <;> rfl

theorem layer_plain_initial_actual_record_key (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (first : state.depth = 0) (selected : LayerNextSelection (layerPlainCountPlan state))
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey (layerPlainCountFreeListing state) (layerPlainCountPlan state) selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn) :
    layerTrackedPlainKey (layerPlainCountFreeListing state)
      (layerPlainProductionInitialActualValue cones state selected) =
        (layerPlainProductionInitialTransition cones (layerPlainProductionCacheData state) chosen fresh pickedReturn).snd := by
  have returnMatch := congrArg (fun key : LayerRawSelectionParameter C => key.fst.snd) keyMatch
  dsimp only [layerFreshSelectionKey, layerPlainProductionSelectionKey] at returnMatch
  rw [layer_plain_initial_actual_key cones state guard first selected,
    layer_plain_selected_target_size_key cones (layerPlainCountFreeListing state) (layerPlainCountPlan state) selected
      chosen fresh pickedReturn keyMatch, returnMatch]
  rfl

theorem layer_plain_initial_transition_cache_exact (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (first : state.depth = 0) (selected : LayerNextSelection (layerPlainCountPlan state))
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey (layerPlainCountFreeListing state) (layerPlainCountPlan state) selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn) :
    layerPlainProductionCacheData (layerPlainProductionInitialActualSuccessor cones state selected) =
      (layerPlainProductionInitialTransition cones (layerPlainProductionCacheData state) chosen fresh pickedReturn).fst :=
  layer_plain_initial_actual_record_cache cones state guard first selected chosen fresh pickedReturn keyMatch

theorem layer_plain_initial_selection_key_legal (_cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (selected : LayerNextSelection (layerPlainCountPlan state)) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey (layerPlainCountFreeListing state) (layerPlainCountPlan state) selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn) :
    LayerPlainProductionSelectionSpec state.focus (layerPlainProductionCacheData state) chosen fresh pickedReturn := by
  have actualGuard : LayerNumericPlainPopulationGuard
      (layerPlainCountStateOfPlan (layerPlainCountFreeListing state) (layerPlainCountPlan state)
        (layerPlainCountValues state)).populations := by
    rw [layer_plain_count_state_roundtrip]
    exact guard
  have legal := (layer_plain_production_selection_realized_iff (layerPlainCountFreeListing state)
    (layerPlainCountPlan state) (layerPlainCountValues state) (layer_plain_count_guard_idle_invariant state guard)
    actualGuard chosen fresh pickedReturn).mp ⟨selected, keyMatch⟩
  rw [layer_plain_count_state_roundtrip] at legal
  exact legal

theorem layer_plain_cache_shifted_spec_congr [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (first second : LayerPlainProductionCacheData C)
    (firstValid : LayerPlainProductionCacheValid focus first) (secondValid : LayerPlainProductionCacheValid focus second)
    (same : first = second) (layers : Nat) (offset : Nat × Nat × Bool) :
    layerPlainProductionCacheShiftedSpec cones focus acyclic first firstValid layers offset =
      layerPlainProductionCacheShiftedSpec cones focus acyclic second secondValid layers offset := by
  cases same
  rfl

/-- The actual initial signed branch uses the numeric cache transition
and output shift. Future enumeration remains only in the reference
specification; this is the exact branch to substitute in the recurrence. -/
theorem layer_plain_initial_signed_numeric_lookup [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (first : state.depth = 0) (selected : LayerNextSelection (layerPlainCountPlan state))
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey (layerPlainCountFreeListing state) (layerPlainCountPlan state) selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn) (layers : Nat) (key : Nat × Nat × Bool) :
    layerFuturePlainSignedStep cones (layerPlainCountFreeListing state) layers (layerPlainCountPlan state)
      selected (layerPlainCountValues state) key =
      let transition := layerPlainProductionInitialTransition cones (layerPlainProductionCacheData state) chosen fresh pickedReturn
      let valid := layer_plain_cache_next_valid state.focus (layerPlainProductionCacheData state)
        (layer_plain_actual_cache_valid state guard (Or.inl first)) chosen fresh (fun _ => 0) pickedReturn
        (layer_plain_initial_selection_key_legal cones state guard selected chosen fresh pickedReturn keyMatch)
      weightedTableLookup (layerPlainProductionCacheShiftedSpec cones state.focus state.acyclic
        transition.fst valid layers transition.snd) key := by
  dsimp only
  rw [layer_plain_initial_signed_root_step cones (layerPlainCountFreeListing state) layers
    (layerPlainCountPlan state) selected first]
  rw [layer_plain_count_absolute_lookup]
  change weightedTableLookup (layerPlainCountShiftedTable cones layers
    (layerPlainProductionInitialActualSuccessor cones state selected)
    (layerTrackedPlainKey (layerPlainCountFreeListing state) (layerPlainProductionInitialActualValue cones state selected))) key = _
  let child := layerPlainProductionInitialActualSuccessor cones state selected
  let childGuard := layer_plain_initial_actual_population_guard cones state guard first selected
  let childOccupied := layer_plain_initial_actual_occupied cones state selected
  rw [layer_plain_actual_cache_shifted_lookup cones child childGuard childOccupied]
  rw [layer_plain_initial_actual_record_key cones state guard first selected chosen fresh pickedReturn keyMatch]
  apply congrArg (fun table => weightedTableLookup table key)
  exact layer_plain_cache_shifted_spec_congr cones state.focus state.acyclic
    (layerPlainProductionCacheData child)
    (layerPlainProductionInitialTransition cones (layerPlainProductionCacheData state) chosen fresh pickedReturn).fst
    (layer_plain_actual_cache_valid child childGuard childOccupied)
    (layer_plain_cache_next_valid state.focus (layerPlainProductionCacheData state)
      (layer_plain_actual_cache_valid state guard (Or.inl first)) chosen fresh (fun _ => 0) pickedReturn
      (layer_plain_initial_selection_key_legal cones state guard selected chosen fresh pickedReturn keyMatch))
    (layer_plain_initial_transition_cache_exact cones state guard first selected chosen fresh pickedReturn keyMatch) layers _

end ReducibleFlow.Formal

