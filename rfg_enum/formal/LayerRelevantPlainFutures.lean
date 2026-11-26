module
public import LayerRelevantClassIncrements
public import LayerPlainFutureState

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F G : Type w}

open Classical

theorem layer_relevant_future_remaining (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second) :
    layerPlacementRemaining (sumListing cones firstFrees) first.position =
      layerPlacementRemaining (sumListing cones secondFrees) second.position :=
  selection_size_marked_relabel _ _ (layerFreeNodeLabels labels) _ _
    (layer_relevant_state_unplaced labels first second same)

/-- Exact direct/return increments and physical degree positivity are
preserved even when the two already-placed virtual-return cohorts differ. -/
theorem layer_relevant_plain_tracked_next (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second) (selected : LayerNextSelection first)
    (config : LayerGoodNextConfiguration first selected.val)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerPlainValuesMatch firstFrees secondFrees labels firstValue secondValue) :
    LayerPlainValuesMatch firstFrees secondFrees labels
      (layerTrackedNext cones firstFrees first selected config firstValue)
      (layerTrackedNext cones secondFrees second
        ((layerRelevantNextSelectionLabels labels first second same).forward selected)
        ((layerRelevantSelectionConfigurationLabels labels first second same selected).forward config) secondValue) where
  direct := by
    change secondValue.direct + _ = firstValue.direct + _
    rw [values.direct, layer_relevant_next_direct_increment cones firstFrees secondFrees labels first second same]
  returnDirect := by
    change layerDegreePositiveBit (secondValue.returnDirect + _) = layerDegreePositiveBit (firstValue.returnDirect + _)
    rw [layer_degree_positive_bit_add, layer_degree_positive_bit_add, values.returnDirect,
      layer_relevant_next_return_direct_increment cones firstFrees secondFrees labels first second same]
  returnIndegree := by
    rw [layer_tracked_next_return_indegree, layer_tracked_next_return_indegree, values.returnIndegree]
    apply congrArg (fun count => layerTrackedReturnIndegree firstFrees firstValue + count)
    exact (weighted_sum_relabel firstFrees secondFrees labels _ _
      (layer_relevant_next_return_shot_increment cones firstFrees secondFrees labels first second same selected config)).symm
  positive := by
    intro f
    change layerDegreePositiveBit (secondValue.degree (labels.forward f) + _) =
      layerDegreePositiveBit (firstValue.degree f + _)
    rw [layer_degree_positive_bit_add, layer_degree_positive_bit_add, values.positive]
    have increment := layer_relevant_new_nonreturn_degree cones firstFrees secondFrees labels first second same selected.val
      ((layerRelevantNextSelectionLabels labels first second same).forward selected).val
      (layer_relevant_next_selection_mark labels first second same selected) config f
    change layerFreshFreeDegree cones firstFrees first selected.val config f =
      layerFreshFreeDegree cones secondFrees second
        ((layerRelevantNextSelectionLabels labels first second same).forward selected).val
        ((layerRelevantSelectionConfigurationLabels labels first second same selected).forward config) (labels.forward f) at increment
    rw [increment]

theorem layer_relevant_plain_future_accumulation (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (layers : Nat) (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerPlainValuesMatch firstFrees secondFrees labels firstValue secondValue)
    (path : LayerFuturePath first layers) :
    LayerPlainValuesMatch firstFrees secondFrees labels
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
      (layer_relevant_plain_tracked_next cones firstFrees secondFrees labels first second same path.fst
        path.snd.fst firstValue secondValue values) path.snd.snd

theorem layer_relevant_plain_future_path_weight (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (layers : Nat) (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerPlainValuesMatch firstFrees secondFrees labels firstValue secondValue)
    (key : Nat × Nat × Bool) (path : LayerFuturePath first layers) :
    layerFuturePlainPathWeight cones firstFrees layers first firstValue key path =
      layerFuturePlainPathWeight cones secondFrees layers second secondValue key
        ((layerRelevantFuturePathLabels labels layers first second same).forward path) := by
  have finalSame := layer_relevant_plain_future_accumulation cones firstFrees secondFrees labels layers
    first second same firstValue secondValue values path
  unfold layerFuturePlainPathWeight
  dsimp only
  rw [layer_plain_terminal_key_transport firstFrees secondFrees labels _ _ finalSame,
    layer_plain_terminal_weight_transport firstFrees secondFrees labels _ _ finalSame]

/-- This preserves every keyed weighted future, not just its total
cardinality. The return-cohort omission is therefore valid for plain DP. -/
theorem layer_relevant_plain_future_table (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (layers : Nat) (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerPlainValuesMatch firstFrees secondFrees labels firstValue secondValue) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones firstFrees layers first firstValue key =
      layerFuturePlainTable cones secondFrees layers second secondValue key :=
  weighted_sum_relabel_integer _ _ (layerRelevantFuturePathLabels labels layers first second same) _ _
    (layer_relevant_plain_future_path_weight cones firstFrees secondFrees labels layers
      first second same firstValue secondValue values key)

theorem layer_relevant_plain_complete_evaluation (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerPlainValuesMatch firstFrees secondFrees labels firstValue secondValue) (key : Nat × Nat × Bool) :
    layerFuturePlainEvaluation cones firstFrees first firstValue key =
      layerFuturePlainEvaluation cones secondFrees second secondValue key := by
  unfold layerFuturePlainEvaluation layerFuturePlainBoundedTable
  rw [layer_relevant_future_remaining cones firstFrees secondFrees labels first second same]
  apply congrArg List.sum
  apply List.map_congr_left
  intro layers _
  exact layer_relevant_plain_future_table cones firstFrees secondFrees labels layers.val
    first second same firstValue secondValue values key

end ReducibleFlow.Formal


