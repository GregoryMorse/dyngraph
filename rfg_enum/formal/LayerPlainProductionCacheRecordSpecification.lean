module
public import LayerPlainProductionCountRecordLabels

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

theorem layer_plain_cache_record_legal [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRecord cones focus cache) :
    LayerPlainProductionSelectionSpec focus cache record.val.fst.fst record.val.snd.val record.val.fst.snd :=
  (layer_plain_production_selection_check_iff cones focus cache
    record.val.fst.fst record.val.snd.val record.val.fst.snd).mp record.property

/-- The exact numeric record branch. Initial and noninitial phases
share the same independently checked record; only the child output
specification still enumerates semantic futures. -/
noncomputable def layerPlainProductionCacheRecordSpec [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (record : LayerPlainProductionRecord cones focus cache) (layers : Nat) (key : Nat × Nat × Bool) : Int :=
  let chosen := record.val.fst.fst
  let fresh := record.val.snd.val
  let pickedReturn := record.val.fst.snd
  let legal := layer_plain_cache_record_legal cones focus cache record
  if layerPlainProductionCacheFirstCheck cones cache = true then
    let transition := layerPlainProductionInitialTransition cones cache chosen fresh pickedReturn
    weightedTableLookup (layerPlainProductionCacheShiftedSpec cones focus acyclic transition.fst
      (layer_plain_cache_next_valid focus cache valid chosen fresh (fun _ => 0) pickedReturn legal)
      layers transition.snd) key
  else
    layerPlainProductionCacheIncoming cones focus cache chosen fresh pickedReturn (fun summary =>
      layerPlainProductionCacheClassContinuation cones focus acyclic cache valid
        chosen fresh pickedReturn legal layers summary key)

theorem layer_plain_cache_record_spec_congr [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (first second : LayerPlainProductionCacheData C)
    (firstValid : LayerPlainProductionCacheValid focus first)
    (secondValid : LayerPlainProductionCacheValid focus second) (same : first = second)
    (record : LayerPlainProductionRecord cones focus first) (layers : Nat) (key : Nat × Nat × Bool) :
    layerPlainProductionCacheRecordSpec cones focus acyclic second secondValid
      ((layerPlainProductionRecordCacheLabels cones focus first second same).forward record) layers key =
    layerPlainProductionCacheRecordSpec cones focus acyclic first firstValid record layers key := by
  cases same
  rfl

open Classical

/- The cardinality is transported through proved equalities, never
re-expanded into all symbolic physical source populations. -/
attribute [local irreducible] numericPopulationTotal

/-- Every literal selected next layer with this checked numeric key
has the same full signed branch value as the numeric record compiler. -/
theorem layer_plain_selected_cache_record_spec [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (occupied : LayerPlainCountOccupied state)
    (record : LayerPlainProductionRecord cones state.focus (layerPlainProductionCacheData state))
    (selected : LayerNextSelection (layerPlainCountPlan state))
    (keyMatch : layerFreshSelectionKey (layerPlainCountFreeListing state) (layerPlainCountPlan state) selected =
      layerPlainProductionSelectionKey record.val.fst.fst record.val.snd.val record.val.fst.snd)
    (layers : Nat) (key : Nat × Nat × Bool) :
    layerFuturePlainSignedStep cones (layerPlainCountFreeListing state) layers (layerPlainCountPlan state)
      selected (layerPlainCountValues state) key =
      layerPlainProductionCacheRecordSpec cones state.focus state.acyclic
        (layerPlainProductionCacheData state) (layer_plain_actual_cache_valid state guard occupied)
        record layers key := by
  dsimp only [layerPlainProductionCacheRecordSpec]
  by_cases first : layerPlainProductionCacheFirstCheck cones (layerPlainProductionCacheData state) = true
  · rw [if_pos first]
    have zeroDepth := (layer_plain_production_first_iff state guard occupied).mp
      ((layer_plain_actual_cache_first state guard).mp
        ((layer_plain_cache_first_check_iff cones (layerPlainProductionCacheData state)).mp first))
    exact layer_plain_initial_signed_numeric_lookup cones state guard zeroDepth selected
      record.val.fst.fst record.val.snd.val record.val.fst.snd keyMatch layers key
  · rw [if_neg first]
    have later : state.depth ≠ 0 := by
      intro zeroDepth
      exact first ((layer_plain_cache_first_check_iff cones (layerPlainProductionCacheData state)).mpr
        ((layer_plain_actual_cache_first state guard).mpr
          ((layer_plain_production_first_iff state guard occupied).mpr zeroDepth)))
    exact layer_plain_noninitial_signed_cache_lookup cones state guard occupied later selected
      record.val.fst.fst record.val.snd.val record.val.fst.snd keyMatch layers key

theorem layer_plain_count_record_sample_spec [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (occupied : LayerPlainCountOccupied state)
    (record : LayerPlainProductionRecord cones state.focus (layerPlainProductionCacheData state))
    (layers : Nat) (key : Nat × Nat × Bool) :
    layerFuturePlainSignedStep cones (layerPlainCountFreeListing state) layers (layerPlainCountPlan state)
      (layerPlainCountRecordSample cones state guard record) (layerPlainCountValues state) key =
      layerPlainProductionCacheRecordSpec cones state.focus state.acyclic
        (layerPlainProductionCacheData state) (layer_plain_actual_cache_valid state guard occupied)
        record layers key :=
  layer_plain_selected_cache_record_spec cones state guard occupied record
    (layerPlainCountRecordSample cones state guard record)
    (layer_plain_count_record_sample_key cones state guard record) layers key

end ReducibleFlow.Formal


