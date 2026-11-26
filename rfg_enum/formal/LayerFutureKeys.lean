module
public import LayerFuturePaths
public import LayerPrefixClassUpdate

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F G : Type w}

open Classical

structure LayerTrackedValues (F : Type w) where
  direct : Nat
  returnDirect : Nat
  degree : F → Nat
  returnShots : F → Nat

structure LayerTrackedValuesMatch (labels : LabelIso F G)
    (first : LayerTrackedValues F) (second : LayerTrackedValues G) : Prop where
  direct : second.direct = first.direct
  returnDirect : second.returnDirect = first.returnDirect
  degree : ∀ f, second.degree (labels.forward f) = first.degree f
  returnShots : ∀ f, second.returnShots (labels.forward f) = first.returnShots f

theorem layer_cohort_return_option (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) :
    second.ret = Option.map labels.forward first.ret := by
  cases firstRet : first.ret with
  | none =>
    cases secondRet : second.ret with
    | none => rfl
    | some g =>
      have original := (same.returnNode (labels.backward g)).mp
        (secondRet.trans (congrArg some (labels.right_inverse g)).symm)
      rw [firstRet] at original
      cases original
  | some f =>
    exact (same.returnNode f).mpr firstRet

noncomputable def layerNextDirectIncrement (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (config : LayerGoodNextConfiguration plan selected.val) : Nat :=
  selectionSize (layerNextTargetListing cones frees selected.val).elements
    (fun target => (config.val target).val.direct = true)

noncomputable def layerNextReturnDirectIncrement (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (config : LayerGoodNextConfiguration plan selected.val) : Nat :=
  match plan.ret with
  | none => 0
  | some r => selectionSize (layerNextTargetListing cones frees selected.val).elements
      (fun target => target.val = .inr r ∧ (config.val target).val.direct = true)

noncomputable def layerNextReturnShotIncrement (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (config : LayerGoodNextConfiguration plan selected.val) (f : F) : Nat :=
  match plan.ret with
  | none => 0
  | some r => layerFreshReturnShotCount cones frees plan selected.val config f r

noncomputable def layerTrackedNext (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (config : LayerGoodNextConfiguration plan selected.val) (old : LayerTrackedValues F) :
    LayerTrackedValues F where
  direct := old.direct + layerNextDirectIncrement cones frees plan selected config
  returnDirect := old.returnDirect + layerNextReturnDirectIncrement cones frees plan selected config
  degree f := old.degree f + layerFreshFreeDegree cones frees plan selected.val config f
  returnShots f := old.returnShots f + layerNextReturnShotIncrement cones frees plan selected config f

theorem layer_next_direct_increment_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) (selected : LayerNextSelection first)
    (config : LayerGoodNextConfiguration first selected.val) :
    layerNextDirectIncrement cones firstFrees first selected config =
      layerNextDirectIncrement cones secondFrees second
        ((layerNextSelectionLabels labels first second same).forward selected)
        ((layerSelectionConfigurationLabels labels first second same selected).forward config) :=
  layer_cohort_new_direct_count cones firstFrees secondFrees labels first second same selected.val
    ((layerNextSelectionLabels labels first second same).forward selected).val
    (layer_next_selection_labels_mark labels first second same selected) config

theorem layer_next_return_direct_increment_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) (selected : LayerNextSelection first)
    (config : LayerGoodNextConfiguration first selected.val) :
    layerNextReturnDirectIncrement cones firstFrees first selected config =
      layerNextReturnDirectIncrement cones secondFrees second
        ((layerNextSelectionLabels labels first second same).forward selected)
        ((layerSelectionConfigurationLabels labels first second same selected).forward config) := by
  have retSame := layer_cohort_return_option labels first second same
  cases ret : first.ret with
  | none => simp [layerNextReturnDirectIncrement, ret, retSame]
  | some r =>
    rw [ret] at retSame
    simp only [Option.map_some] at retSame
    unfold layerNextReturnDirectIncrement
    rw [ret, retSame]
    exact layer_cohort_new_return_direct_count cones firstFrees secondFrees labels first second same selected.val
      ((layerNextSelectionLabels labels first second same).forward selected).val
      (layer_next_selection_labels_mark labels first second same selected) config r

theorem layer_next_return_shot_increment_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) (selected : LayerNextSelection first)
    (config : LayerGoodNextConfiguration first selected.val) (f : F) :
    layerNextReturnShotIncrement cones firstFrees first selected config f =
      layerNextReturnShotIncrement cones secondFrees second
        ((layerNextSelectionLabels labels first second same).forward selected)
        ((layerSelectionConfigurationLabels labels first second same selected).forward config) (labels.forward f) := by
  have retSame := layer_cohort_return_option labels first second same
  cases ret : first.ret with
  | none => simp [layerNextReturnShotIncrement, ret, retSame]
  | some r =>
    rw [ret] at retSame
    simp only [Option.map_some] at retSame
    unfold layerNextReturnShotIncrement
    rw [ret, retSame]
    exact layer_cohort_new_return_shot_count cones firstFrees secondFrees labels first second same selected.val
      ((layerNextSelectionLabels labels first second same).forward selected).val
      (layer_next_selection_labels_mark labels first second same selected) config f r

theorem layer_tracked_next_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) (selected : LayerNextSelection first)
    (config : LayerGoodNextConfiguration first selected.val)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerTrackedValuesMatch labels firstValue secondValue) :
    LayerTrackedValuesMatch labels (layerTrackedNext cones firstFrees first selected config firstValue)
      (layerTrackedNext cones secondFrees second
        ((layerNextSelectionLabels labels first second same).forward selected)
        ((layerSelectionConfigurationLabels labels first second same selected).forward config) secondValue) where
  direct := by
    change secondValue.direct + _ = firstValue.direct + _
    rw [values.direct, layer_next_direct_increment_transport cones firstFrees secondFrees labels first second same]
  returnDirect := by
    change secondValue.returnDirect + _ = firstValue.returnDirect + _
    rw [values.returnDirect, layer_next_return_direct_increment_transport cones firstFrees secondFrees labels first second same]
  degree := by
    intro f
    change secondValue.degree (labels.forward f) + _ = firstValue.degree f + _
    rw [values.degree]
    exact congrArg (fun degree => firstValue.degree f + degree)
      (layer_cohort_new_nonreturn_degree cones firstFrees secondFrees labels first second same selected.val
        ((layerNextSelectionLabels labels first second same).forward selected).val
        (layer_next_selection_labels_mark labels first second same selected) config f).symm
  returnShots := by
    intro f
    change secondValue.returnShots (labels.forward f) + _ = firstValue.returnShots f + _
    rw [values.returnShots,
      layer_next_return_shot_increment_transport cones firstFrees secondFrees labels first second same]

/-- Accumulate literal direct, physical-degree and return-edge counts
along the concrete future. This is independent of the compressed DP. -/
noncomputable def layerFutureAccumulate (cones : FiniteListing C) (frees : FiniteListing F) :
    (layers : Nat) → (plan : LayerPrefixPlan C F) → LayerTrackedValues F →
      LayerFuturePath plan layers → LayerTrackedValues F
  | 0, _, value, _ => value
  | layers + 1, plan, value, path => layerFutureAccumulate cones frees layers
      (layerSelectionSuccessor plan path.fst) (layerTrackedNext cones frees plan path.fst path.snd.fst value)
      path.snd.snd

theorem layer_future_accumulation_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (layers : Nat) (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerTrackedValuesMatch labels firstValue secondValue) (path : LayerFuturePath first layers) :
    LayerTrackedValuesMatch labels (layerFutureAccumulate cones firstFrees layers first firstValue path)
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
      (layer_tracked_next_transport cones firstFrees secondFrees labels first second same path.fst
        path.snd.fst firstValue secondValue values) path.snd.snd

noncomputable def layerTrackedPlainTerminalWeight (frees : FiniteListing F) (value : LayerTrackedValues F) : Nat :=
  2 ^ selectionSize frees.elements (fun f => value.degree f ≠ 0)

noncomputable def layerTrackedReturnIndegree (frees : FiniteListing F) (value : LayerTrackedValues F) : Nat :=
  (frees.elements.map value.returnShots).sum

theorem layer_tracked_plain_terminal_transport (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (labels : LabelIso F G) (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerTrackedValuesMatch labels firstValue secondValue) :
    layerTrackedPlainTerminalWeight firstFrees firstValue = layerTrackedPlainTerminalWeight secondFrees secondValue := by
  unfold layerTrackedPlainTerminalWeight
  apply congrArg (fun size => 2 ^ size)
  exact selection_size_marked_relabel firstFrees secondFrees labels _ _ (fun f => by rw [values.degree])

theorem layer_tracked_return_indegree_transport (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (labels : LabelIso F G) (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerTrackedValuesMatch labels firstValue secondValue) :
    layerTrackedReturnIndegree firstFrees firstValue = layerTrackedReturnIndegree secondFrees secondValue :=
  weighted_sum_relabel firstFrees secondFrees labels _ _ (fun f => (values.returnShots f).symm)

end ReducibleFlow.Formal

