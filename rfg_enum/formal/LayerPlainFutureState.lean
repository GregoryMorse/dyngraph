module
public import LayerFutureRecurrence
public import WeightedGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F G : Type w}

open Classical

/-- Plain mode retains only degree positivity, the two root/return key
scalars and total return indegree, not the refined per-source counts. -/
structure LayerPlainValuesMatch (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (labels : LabelIso F G) (first : LayerTrackedValues F) (second : LayerTrackedValues G) : Prop where
  direct : second.direct = first.direct
  returnDirect : layerDegreePositiveBit second.returnDirect = layerDegreePositiveBit first.returnDirect
  returnIndegree : layerTrackedReturnIndegree secondFrees second = layerTrackedReturnIndegree firstFrees first
  positive : ∀ f, layerDegreePositiveBit (second.degree (labels.forward f)) = layerDegreePositiveBit (first.degree f)

theorem layer_tracked_next_return_indegree (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (config : LayerGoodNextConfiguration plan selected.val) (old : LayerTrackedValues F) :
    layerTrackedReturnIndegree frees (layerTrackedNext cones frees plan selected config old) =
      layerTrackedReturnIndegree frees old +
        (frees.elements.map (layerNextReturnShotIncrement cones frees plan selected config)).sum :=
  sum_map_add_weights frees.elements old.returnShots (layerNextReturnShotIncrement cones frees plan selected config)

theorem layer_plain_tracked_next_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) (selected : LayerNextSelection first)
    (config : LayerGoodNextConfiguration first selected.val)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerPlainValuesMatch firstFrees secondFrees labels firstValue secondValue) :
    LayerPlainValuesMatch firstFrees secondFrees labels
      (layerTrackedNext cones firstFrees first selected config firstValue)
      (layerTrackedNext cones secondFrees second
        ((layerNextSelectionLabels labels first second same).forward selected)
        ((layerSelectionConfigurationLabels labels first second same selected).forward config) secondValue) where
  direct := by
    change secondValue.direct + _ = firstValue.direct + _
    rw [values.direct, layer_next_direct_increment_transport cones firstFrees secondFrees labels first second same]
  returnDirect := by
    change layerDegreePositiveBit (secondValue.returnDirect + _) = layerDegreePositiveBit (firstValue.returnDirect + _)
    rw [layer_degree_positive_bit_add, layer_degree_positive_bit_add, values.returnDirect,
      layer_next_return_direct_increment_transport cones firstFrees secondFrees labels first second same]
  returnIndegree := by
    rw [layer_tracked_next_return_indegree, layer_tracked_next_return_indegree, values.returnIndegree]
    apply congrArg (fun count => layerTrackedReturnIndegree firstFrees firstValue + count)
    exact (weighted_sum_relabel firstFrees secondFrees labels _ _
      (layer_next_return_shot_increment_transport cones firstFrees secondFrees labels first second same selected config)).symm
  positive := by
    intro f
    change layerDegreePositiveBit (secondValue.degree (labels.forward f) + _) =
      layerDegreePositiveBit (firstValue.degree f + _)
    rw [layer_degree_positive_bit_add, layer_degree_positive_bit_add, values.positive]
    have increment := layer_cohort_new_nonreturn_degree cones firstFrees secondFrees labels first second same selected.val
      ((layerNextSelectionLabels labels first second same).forward selected).val
      (layer_next_selection_labels_mark labels first second same selected) config f
    change layerFreshFreeDegree cones firstFrees first selected.val config f =
      layerFreshFreeDegree cones secondFrees second
        ((layerNextSelectionLabels labels first second same).forward selected).val
        ((layerSelectionConfigurationLabels labels first second same selected).forward config) (labels.forward f) at increment
    rw [increment]

theorem layer_plain_future_accumulation_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (layers : Nat) (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerPlainValuesMatch firstFrees secondFrees labels firstValue secondValue)
    (path : LayerFuturePath first layers) :
    LayerPlainValuesMatch firstFrees secondFrees labels
      (layerFutureAccumulate cones firstFrees layers first firstValue path)
      (layerFutureAccumulate cones secondFrees layers second secondValue
        ((layerFuturePathLabels labels layers first second same).forward path)) := by
  induction layers generalizing first second firstValue secondValue with
  | zero => exact values
  | succ layers ih =>
    exact ih (layerSelectionSuccessor first path.fst)
      (layerSelectionSuccessor second ((layerNextSelectionLabels labels first second same).forward path.fst))
      (layer_selection_successor_match labels first second same path.fst)
      (layerTrackedNext cones firstFrees first path.fst path.snd.fst firstValue)
      (layerTrackedNext cones secondFrees second
        ((layerNextSelectionLabels labels first second same).forward path.fst)
        ((layerSelectionConfigurationLabels labels first second same path.fst).forward path.snd.fst) secondValue)
      (layer_plain_tracked_next_transport cones firstFrees secondFrees labels first second same path.fst
        path.snd.fst firstValue secondValue values) path.snd.snd

theorem layer_plain_terminal_key_transport (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (labels : LabelIso F G) (first : LayerTrackedValues F) (second : LayerTrackedValues G)
    (same : LayerPlainValuesMatch firstFrees secondFrees labels first second) :
    layerTrackedPlainKey firstFrees first = layerTrackedPlainKey secondFrees second := by
  change (first.direct, layerTrackedReturnIndegree firstFrees first, layerDegreePositiveBit first.returnDirect) =
    (second.direct, layerTrackedReturnIndegree secondFrees second, layerDegreePositiveBit second.returnDirect)
  rw [same.direct, same.returnDirect, same.returnIndegree]

theorem layer_plain_terminal_weight_transport (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (labels : LabelIso F G) (first : LayerTrackedValues F) (second : LayerTrackedValues G)
    (same : LayerPlainValuesMatch firstFrees secondFrees labels first second) :
    layerTrackedPlainTerminalWeight firstFrees first = layerTrackedPlainTerminalWeight secondFrees second := by
  unfold layerTrackedPlainTerminalWeight
  apply congrArg (fun size => 2 ^ size)
  apply selection_size_marked_relabel firstFrees secondFrees labels
  intro f
  have flags := Bool.eq_iff_iff.mp (same.positive f)
  simpa only [layerDegreePositiveBit, decide_eq_true_eq] using flags

theorem layer_plain_future_path_weight_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (layers : Nat) (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerPlainValuesMatch firstFrees secondFrees labels firstValue secondValue)
    (key : Nat × Nat × Bool) (path : LayerFuturePath first layers) :
    layerFuturePlainPathWeight cones firstFrees layers first firstValue key path =
      layerFuturePlainPathWeight cones secondFrees layers second secondValue key
        ((layerFuturePathLabels labels layers first second same).forward path) := by
  have finalSame := layer_plain_future_accumulation_transport cones firstFrees secondFrees labels layers
    first second same firstValue secondValue values path
  unfold layerFuturePlainPathWeight
  dsimp only
  rw [layer_plain_terminal_key_transport firstFrees secondFrees labels _ _ finalSame,
    layer_plain_terminal_weight_transport firstFrees secondFrees labels _ _ finalSame]

theorem layer_plain_future_table_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (layers : Nat) (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerPlainValuesMatch firstFrees secondFrees labels firstValue secondValue) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones firstFrees layers first firstValue key =
      layerFuturePlainTable cones secondFrees layers second secondValue key :=
  weighted_sum_relabel_integer _ _ (layerFuturePathLabels labels layers first second same) _ _
    (layer_plain_future_path_weight_transport cones firstFrees secondFrees labels layers
      first second same firstValue secondValue values key)

theorem layer_plain_future_complete_evaluation_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerPlainValuesMatch firstFrees secondFrees labels firstValue secondValue) (key : Nat × Nat × Bool) :
    layerFuturePlainEvaluation cones firstFrees first firstValue key =
      layerFuturePlainEvaluation cones secondFrees second secondValue key := by
  unfold layerFuturePlainEvaluation layerFuturePlainBoundedTable
  rw [layer_future_remaining_transport cones firstFrees secondFrees labels first second same]
  apply congrArg List.sum
  apply List.map_congr_left
  intro layers _
  exact layer_plain_future_table_transport cones firstFrees secondFrees labels layers.val
    first second same firstValue secondValue values key

/-- Memoized plain futures return relative root/return increments. The
actual old degree affects terminal escapes only through its positivity. -/
noncomputable def layerPrefixPlainFutureSeed (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan) : LayerTrackedValues F where
  direct := 0
  returnDirect := 0
  degree := layerPrefixFreeDegree cones frees plan history
  returnShots := fun _ => 0

noncomputable def layerPrefixPlainPopulationLabels (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (firstHistory : LayerGoodPrefixConfiguration first) (secondHistory : LayerGoodPrefixConfiguration second)
    (focus : ∀ c, second.focus c = first.focus c)
    (cohorts : ∀ c, layerPlacementCohort second (.inl c) = layerPlacementCohort first (.inl c))
    (initial : second.depth = 0 ↔ first.depth = 0)
    (same : ∀ tag, (tagFiberListing firstFrees (layerFreeCohortValueTag first (fun f =>
        layerDegreePositiveBit (layerPrefixFreeDegree cones firstFrees first firstHistory f))) tag).elements.length =
      (tagFiberListing secondFrees (layerFreeCohortValueTag second (fun f =>
        layerDegreePositiveBit (layerPrefixFreeDegree cones secondFrees second secondHistory f))) tag).elements.length) :
    {labels : LabelIso F G // LayerCohortStateMatch labels first second ∧
      LayerPlainValuesMatch firstFrees secondFrees labels (layerPrefixPlainFutureSeed cones firstFrees first firstHistory)
        (layerPrefixPlainFutureSeed cones secondFrees second secondHistory)} := by
  let colored := equalLayerCohortValuePopulationLabels firstFrees secondFrees first second
    (fun f => layerDegreePositiveBit (layerPrefixFreeDegree cones firstFrees first firstHistory f))
    (fun f => layerDegreePositiveBit (layerPrefixFreeDegree cones secondFrees second secondHistory f))
    focus cohorts initial same
  refine ⟨colored.val, colored.property.1, rfl, rfl, ?_, colored.property.2⟩
  change (secondFrees.elements.map (fun _ => (0 : Nat))).sum =
    (firstFrees.elements.map (fun _ => (0 : Nat))).sum
  rw [sum_map_zero_weights, sum_map_zero_weights]

theorem layer_prefix_plain_population_complete_future (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (firstHistory : LayerGoodPrefixConfiguration first) (secondHistory : LayerGoodPrefixConfiguration second)
    (focus : ∀ c, second.focus c = first.focus c)
    (cohorts : ∀ c, layerPlacementCohort second (.inl c) = layerPlacementCohort first (.inl c))
    (initial : second.depth = 0 ↔ first.depth = 0)
    (same : ∀ tag, (tagFiberListing firstFrees (layerFreeCohortValueTag first (fun f =>
        layerDegreePositiveBit (layerPrefixFreeDegree cones firstFrees first firstHistory f))) tag).elements.length =
      (tagFiberListing secondFrees (layerFreeCohortValueTag second (fun f =>
        layerDegreePositiveBit (layerPrefixFreeDegree cones secondFrees second secondHistory f))) tag).elements.length)
    (key : Nat × Nat × Bool) :
    layerFuturePlainEvaluation cones firstFrees first (layerPrefixPlainFutureSeed cones firstFrees first firstHistory) key =
      layerFuturePlainEvaluation cones secondFrees second (layerPrefixPlainFutureSeed cones secondFrees second secondHistory) key := by
  let labels := layerPrefixPlainPopulationLabels cones firstFrees secondFrees first second
    firstHistory secondHistory focus cohorts initial same
  exact layer_plain_future_complete_evaluation_transport cones firstFrees secondFrees labels.val
    first second labels.property.1 _ _ labels.property.2 key

end ReducibleFlow.Formal

