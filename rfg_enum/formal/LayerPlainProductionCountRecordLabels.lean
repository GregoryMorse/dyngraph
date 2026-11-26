module
public import LayerPlainProductionCacheClassContinuation
public import LayerPlainProductionRecordListing

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- Equality transport between the independently generated checked
record domains. It changes no numeric cone/return/fresh coordinate. -/
def layerPlainProductionRecordCacheLabels [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (first second : LayerPlainProductionCacheData C) (same : first = second) :
    LabelIso (LayerPlainProductionRecord cones focus first)
      (LayerPlainProductionRecord cones focus second) := by
  cases same
  exact ⟨id, id, fun _ => rfl, fun _ => rfl⟩

theorem layer_plain_record_cache_labels_key [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (first second : LayerPlainProductionCacheData C) (same : first = second)
    (record : LayerPlainProductionRecord cones focus first) :
    layerPlainProductionRecordKey second
      ((layerPlainProductionRecordCacheLabels cones focus first second same).forward record).val =
      layerPlainProductionRecordKey first record.val := by
  cases same
  rfl

theorem layer_plain_record_cache_labels_fresh [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (first second : LayerPlainProductionCacheData C) (same : first = second)
    (record : LayerPlainProductionRecord cones focus first) :
    ((layerPlainProductionRecordCacheLabels cones focus first second same).forward record).val.snd.val =
      record.val.snd.val :=
  congrArg (fun key : LayerRawSelectionParameter C => key.snd)
    (layer_plain_record_cache_labels_key cones focus first second same record)

theorem layer_plain_count_roundtrip_population_guard (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) :
    LayerNumericPlainPopulationGuard
      (layerPlainCountStateOfPlan (layerPlainCountFreeListing state)
        (layerPlainCountPlan state) (layerPlainCountValues state)).populations := by
  rw [layer_plain_count_state_roundtrip state]
  exact guard

open Classical

/-- The actual count state's cache record is bijective to the literal
cone/return/fresh parameter family. Choice appears only in later
semantic samples, not in this numeric record listing. -/
noncomputable def layerPlainCountRecordParameterLabels [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations) :
    LabelIso (LayerPlainProductionRecord cones state.focus (layerPlainProductionCacheData state))
      (LayerSelectionParameter (layerPlainCountFreeListing state) (layerPlainCountPlan state)) :=
  (layerPlainProductionRecordCacheLabels cones state.focus (layerPlainProductionCacheData state)
    (layerPlainProductionCacheData (layerPlainCountStateOfPlan (layerPlainCountFreeListing state)
      (layerPlainCountPlan state) (layerPlainCountValues state)))
    (congrArg layerPlainProductionCacheData (layer_plain_count_state_roundtrip state).symm)).trans
      (layerPlainProductionParameterLabels cones (layerPlainCountFreeListing state) (layerPlainCountPlan state)
        (layerPlainCountValues state) (layer_plain_count_guard_idle_invariant state guard)
        (layer_plain_count_roundtrip_population_guard state guard))

/- Cardinality transport uses the proved count-state roundtrip, not
definitional expansion of every numeric source-population sum. -/
attribute [local irreducible] numericPopulationTotal

theorem layer_plain_count_record_parameter_key [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (record : LayerPlainProductionRecord cones state.focus (layerPlainProductionCacheData state)) :
    ((layerPlainCountRecordParameterLabels cones state guard).forward record).val =
      layerPlainProductionRecordKey (layerPlainProductionCacheData state) record.val := by
  dsimp only [layerPlainCountRecordParameterLabels, LabelIso.trans,
    layerPlainProductionParameterLabels, layerPlainProductionRecordToParameter]
  exact layer_plain_record_cache_labels_key cones state.focus (layerPlainProductionCacheData state)
    (layerPlainProductionCacheData (layerPlainCountStateOfPlan (layerPlainCountFreeListing state)
      (layerPlainCountPlan state) (layerPlainCountValues state)))
    (congrArg layerPlainProductionCacheData (layer_plain_count_state_roundtrip state).symm) record

noncomputable def layerPlainCountRecordSample [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (record : LayerPlainProductionRecord cones state.focus (layerPlainProductionCacheData state)) :
    LayerNextSelection (layerPlainCountPlan state) :=
  layerSelectionParameterSample (layerPlainCountFreeListing state) (layerPlainCountPlan state)
    ((layerPlainCountRecordParameterLabels cones state guard).forward record)

theorem layer_plain_count_record_sample_key [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (record : LayerPlainProductionRecord cones state.focus (layerPlainProductionCacheData state)) :
    layerFreshSelectionKey (layerPlainCountFreeListing state) (layerPlainCountPlan state)
      (layerPlainCountRecordSample cones state guard record) =
      layerPlainProductionSelectionKey record.val.fst.fst record.val.snd.val record.val.fst.snd :=
  (layer_selection_parameter_sample_key (layerPlainCountFreeListing state) (layerPlainCountPlan state)
    ((layerPlainCountRecordParameterLabels cones state guard).forward record)).trans
      (layer_plain_count_record_parameter_key cones state guard record)

/-- Complete weighted parameter transport. The actual cache's u
and the record's fresh count give the exact binomial coefficient. -/
theorem layer_plain_count_record_weighted_sum [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (value : LayerSelectionParameter (layerPlainCountFreeListing state) (layerPlainCountPlan state) → Int) :
    ((layerPlainProductionRecordListing cones state.focus (layerPlainProductionCacheData state)).elements.map
      (fun record => (Binomial (layerPlainProductionCacheData state).unplacedPhysical record.val.snd.val : Int) *
        value ((layerPlainCountRecordParameterLabels cones state guard).forward record))).sum =
      ((layerSelectionParameterListing cones (layerPlainCountFreeListing state)
        (layerPlainCountPlan state)).elements.map (fun parameter =>
          (Binomial (layerPlainProductionCacheData state).unplacedPhysical parameter.val.snd : Int) *
            value parameter)).sum := by
  apply weighted_sum_relabel_integer _ _ (layerPlainCountRecordParameterLabels cones state guard)
  intro record
  have fresh := congrArg (fun key : LayerRawSelectionParameter C => key.snd)
    (layer_plain_count_record_parameter_key cones state guard record)
  change ((layerPlainCountRecordParameterLabels cones state guard).forward record).val.snd =
    record.val.snd.val at fresh
  rw [fresh]

end ReducibleFlow.Formal

