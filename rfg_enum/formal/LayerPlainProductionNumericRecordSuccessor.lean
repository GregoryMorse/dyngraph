module
public import LayerPlainProductionCacheRecordSpecification

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

open Classical

attribute [local irreducible] numericPopulationTotal

theorem layer_plain_count_cache_fresh_budget (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) :
    selectionSize (layerPlainCountFreeListing state).elements (LayerFreshAllowed (layerPlainCountPlan state)) =
      (layerPlainProductionCacheData state).unplacedPhysical :=
  (layer_plain_production_unplaced_selection_count (layerPlainCountFreeListing state) (layerPlainCountPlan state)
    (layerPlainCountValues state) (layer_plain_count_guard_idle_invariant state guard)).symm.trans
      (congrArg (fun next : LayerPlainCountState C => (layerPlainProductionCacheData next).unplacedPhysical)
        (layer_plain_count_state_roundtrip state))

/-- The literal full successor is grouped by the actual state's
independent numeric record listing, with no reconstructed-parent cache
left in the outer loop or its binomial coefficient. -/
theorem layer_plain_count_record_signed_successor [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (layers : Nat) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones (layerPlainCountFreeListing state) (layers + 1)
      (layerPlainCountPlan state) (layerPlainCountValues state) key =
      ((layerPlainProductionRecordListing cones state.focus (layerPlainProductionCacheData state)).elements.map
        (fun record => (Binomial (layerPlainProductionCacheData state).unplacedPhysical record.val.snd.val : Int) *
          layerFuturePlainSignedStep cones (layerPlainCountFreeListing state) layers (layerPlainCountPlan state)
            (layerPlainCountRecordSample cones state guard record) (layerPlainCountValues state) key)).sum := by
  have literal := layer_future_plain_parameter_histogram_successor cones (layerPlainCountFreeListing state)
    layers (layerPlainCountPlan state) (layerPlainCountValues state)
    (layer_plain_count_guard_idle_invariant state guard) key
  have transport := layer_plain_count_record_weighted_sum cones state guard (fun parameter =>
    layerFuturePlainSignedStep cones (layerPlainCountFreeListing state) layers (layerPlainCountPlan state)
      (layerSelectionParameterSample (layerPlainCountFreeListing state) (layerPlainCountPlan state) parameter)
      (layerPlainCountValues state) key)
  refine literal.trans (Eq.trans ?_ transport.symm)
  apply congrArg List.sum
  apply List.map_congr_left
  intro parameter _
  apply layer_plain_nat_coefficient_value_congr _ _ _ _
    (congrArg (fun budget => Binomial budget parameter.val.snd) (layer_plain_count_cache_fresh_budget state guard))
  exact layer_plain_regime_histogram_step_exact cones (layerPlainCountFreeListing state) layers
    (layerPlainCountPlan state)
    (layerSelectionParameterSample (layerPlainCountFreeListing state) (layerPlainCountPlan state) parameter)
    (layerPlainCountValues state) (layer_plain_count_guard_idle_invariant state guard) key

/-- Full checked record loop. Its only remaining semantic work is in
the child output specifications of the verified numeric branch. -/
noncomputable def layerPlainProductionCacheRecordsSpec [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (layers : Nat) (key : Nat × Nat × Bool) : Int :=
  ((layerPlainProductionRecordListing cones focus cache).elements.map (fun record =>
    (Binomial cache.unplacedPhysical record.val.snd.val : Int) *
      layerPlainProductionCacheRecordSpec cones focus acyclic cache valid record layers key)).sum

theorem layer_plain_cache_records_spec_congr [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (first second : LayerPlainProductionCacheData C)
    (firstValid : LayerPlainProductionCacheValid focus first)
    (secondValid : LayerPlainProductionCacheValid focus second) (same : first = second)
    (layers : Nat) (key : Nat × Nat × Bool) :
    layerPlainProductionCacheRecordsSpec cones focus acyclic first firstValid layers key =
      layerPlainProductionCacheRecordsSpec cones focus acyclic second secondValid layers key := by
  cases same
  rfl

/-- Every actual guarded occupied count state has exactly the complete
numeric record successor, including its phase switch and key shifts. -/
theorem layer_plain_count_numeric_record_successor [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (occupied : LayerPlainCountOccupied state) (layers : Nat) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones (layerPlainCountFreeListing state) (layers + 1)
      (layerPlainCountPlan state) (layerPlainCountValues state) key =
      layerPlainProductionCacheRecordsSpec cones state.focus state.acyclic
        (layerPlainProductionCacheData state) (layer_plain_actual_cache_valid state guard occupied) layers key := by
  refine (layer_plain_count_record_signed_successor cones state guard layers key).trans ?_
  unfold layerPlainProductionCacheRecordsSpec
  apply congrArg List.sum
  apply List.map_congr_left
  intro record _
  exact congrArg (fun value => (Binomial (layerPlainProductionCacheData state).unplacedPhysical
    record.val.snd.val : Int) * value)
      (layer_plain_count_record_sample_spec cones state guard occupied record layers key)

/-- This is the exact cache-only one-step recurrence, not a
recurrence on a narrower proxy object. It holds for every valid cache;
child future tables still have their mathematical specification here. -/
theorem layer_plain_cache_future_numeric_record_successor [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (layers : Nat) (key : Nat × Nat × Bool) :
    layerPlainProductionCacheFutureSpec cones focus acyclic cache valid (layers + 1) key =
      layerPlainProductionCacheRecordsSpec cones focus acyclic cache valid layers key := by
  let state := layerPlainProductionCanonicalState cones focus acyclic cache valid
  let guard := layer_plain_canonical_state_population_guard cones focus acyclic cache valid
  let occupied := layer_plain_canonical_state_occupied cones focus acyclic cache valid
  have actual := layer_plain_count_numeric_record_successor cones state guard occupied layers key
  refine actual.trans ?_
  exact layer_plain_cache_records_spec_congr cones focus acyclic (layerPlainProductionCacheData state) cache
    (layer_plain_actual_cache_valid state guard occupied) valid
    (layer_plain_canonical_state_cache_exact cones focus acyclic cache valid) layers key

end ReducibleFlow.Formal


