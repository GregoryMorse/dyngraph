module
public import LayerRelevantPlainFutures
public import LayerRefinedTerminalEvaluation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F G : Type w}

open Classical

/-- Full degree and return-shot counters are transported under the
physical-cohort plus return-status relation. Equality of a placed
virtual return's previous/older cohort is not required. -/
theorem layer_relevant_tracked_next (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second) (selected : LayerNextSelection first)
    (config : LayerGoodNextConfiguration first selected.val)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerTrackedValuesMatch labels firstValue secondValue) :
    LayerTrackedValuesMatch labels
      (layerTrackedNext cones firstFrees first selected config firstValue)
      (layerTrackedNext cones secondFrees second
        ((layerRelevantNextSelectionLabels labels first second same).forward selected)
        ((layerRelevantSelectionConfigurationLabels labels first second same selected).forward config) secondValue) where
  direct := by
    change secondValue.direct + _ = firstValue.direct + _
    rw [values.direct, layer_relevant_next_direct_increment cones firstFrees secondFrees labels first second same]
  returnDirect := by
    change secondValue.returnDirect + _ = firstValue.returnDirect + _
    rw [values.returnDirect,
      layer_relevant_next_return_direct_increment cones firstFrees secondFrees labels first second same]
  degree := by
    intro source
    change secondValue.degree (labels.forward source) + _ = firstValue.degree source + _
    rw [values.degree]
    have increment := layer_relevant_new_nonreturn_degree cones firstFrees secondFrees labels first second same
      selected.val ((layerRelevantNextSelectionLabels labels first second same).forward selected).val
      (layer_relevant_next_selection_mark labels first second same selected) config source
    change layerFreshFreeDegree cones firstFrees first selected.val config source =
      layerFreshFreeDegree cones secondFrees second
        ((layerRelevantNextSelectionLabels labels first second same).forward selected).val
        ((layerRelevantSelectionConfigurationLabels labels first second same selected).forward config)
        (labels.forward source) at increment
    rw [increment]
  returnShots := by
    intro source
    change secondValue.returnShots (labels.forward source) + _ = firstValue.returnShots source + _
    rw [values.returnShots,
      layer_relevant_next_return_shot_increment cones firstFrees secondFrees labels first second same]

/-- The existing literal future-path bijection preserves every
tracked counter, not only positivity or marginal totals. -/
theorem layer_relevant_tracked_future_accumulation (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (layers : Nat) (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerTrackedValuesMatch labels firstValue secondValue)
    (path : LayerFuturePath first layers) :
    LayerTrackedValuesMatch labels
      (layerFutureAccumulate cones firstFrees layers first firstValue path)
      (layerFutureAccumulate cones secondFrees layers second secondValue
        ((layerRelevantFuturePathLabels labels layers first second same).forward path)) := by
  induction layers generalizing first second firstValue secondValue with
  | zero => exact values
  | succ layers ih =>
    exact ih (layerSelectionSuccessor first path.fst)
      (layerSelectionSuccessor second ((layerRelevantNextSelectionLabels labels first second same).forward path.fst))
      (layer_relevant_state_successor labels first second same path.fst)
      (layerTrackedNext cones firstFrees first path.fst path.snd.fst firstValue)
      (layerTrackedNext cones secondFrees second
        ((layerRelevantNextSelectionLabels labels first second same).forward path.fst)
        ((layerRelevantSelectionConfigurationLabels labels first second same path.fst).forward path.snd.fst) secondValue)
      (layer_relevant_tracked_next cones firstFrees secondFrees labels first second same path.fst
        path.snd.fst firstValue secondValue values) path.snd.snd

theorem layer_relevant_refined_future_path_weight (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (layers : Nat) (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerTrackedValuesMatch labels firstValue secondValue)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) (path : LayerFuturePath first layers) :
    layerFutureRefinedPathWeight cones firstFrees layers first firstValue key histogram path =
      layerFutureRefinedPathWeight cones secondFrees layers second secondValue key histogram
        ((layerRelevantFuturePathLabels labels layers first second same).forward path) := by
  have finalSame := layer_relevant_tracked_future_accumulation cones firstFrees secondFrees labels layers
    first second same firstValue secondValue values path
  unfold layerFutureRefinedPathWeight
  dsimp only
  rw [layer_tracked_plain_key_transport firstFrees secondFrees labels _ _ finalSame,
    layer_tracked_refined_terminal_weight_transport firstFrees secondFrees labels _ _ finalSame]

theorem layer_relevant_refined_future_table (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (layers : Nat) (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerTrackedValuesMatch labels firstValue secondValue)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedTable cones firstFrees layers first firstValue key histogram =
      layerFutureRefinedTable cones secondFrees layers second secondValue key histogram :=
  weighted_sum_relabel_integer _ _ (layerRelevantFuturePathLabels labels layers first second same) _ _
    (layer_relevant_refined_future_path_weight cones firstFrees secondFrees labels layers
      first second same firstValue secondValue values key histogram)

theorem layer_relevant_refined_complete_evaluation (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerTrackedValuesMatch labels firstValue secondValue)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedEvaluation cones firstFrees first firstValue key histogram =
      layerFutureRefinedEvaluation cones secondFrees second secondValue key histogram := by
  unfold layerFutureRefinedEvaluation layerFutureRefinedBoundedTable
  rw [layer_relevant_future_remaining cones firstFrees secondFrees labels first second same]
  apply congrArg List.sum
  apply List.map_congr_left
  intro layers _
  exact layer_relevant_refined_future_table cones firstFrees secondFrees labels layers.val
    first second same firstValue secondValue values key histogram

theorem layer_relevant_refined_population_complete_evaluation (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerTrackedValuesMatch labels firstValue secondValue)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedPopulationEvaluation cones firstFrees first firstValue key histogram =
      layerFutureRefinedPopulationEvaluation cones secondFrees second secondValue key histogram := by
  rw [layer_future_refined_population_evaluation, layer_future_refined_population_evaluation]
  exact layer_relevant_refined_complete_evaluation cones firstFrees secondFrees labels
    first second same firstValue secondValue values key histogram

end ReducibleFlow.Formal


