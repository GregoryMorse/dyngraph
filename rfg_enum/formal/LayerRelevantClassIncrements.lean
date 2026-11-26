module
public import LayerRelevantFuturePaths
public import LayerFutureKeys

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F G : Type w}

open Classical

noncomputable def layerRelevantSelectionConfigurationLabels (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second) (selected : LayerNextSelection first) :
    LabelIso (LayerGoodNextConfiguration first selected.val)
      (LayerGoodNextConfiguration second
        ((layerRelevantNextSelectionLabels labels first second same).forward selected).val) :=
  layerRelevantNextConfigurationLabels labels first second same selected.val
    ((layerRelevantNextSelectionLabels labels first second same).forward selected).val
    (layer_relevant_next_selection_mark labels first second same selected)

theorem layer_relevant_return_option (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second) :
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
  | some f => exact (same.returnNode f).mpr firstRet

theorem layer_relevant_physical_target (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second) (node : Sum C F) :
    LevelPhysicalNode second.ret ((layerFreeNodeLabels labels).forward node) ↔ LevelPhysicalNode first.ret node := by
  cases node with
  | inl c => rfl
  | inr f => exact not_congr (same.returnNode f)

theorem layer_relevant_new_direct_count (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (config : LayerGoodNextConfiguration first firstSelected) :
    selectionSize (layerNextTargetListing cones firstFrees firstSelected).elements
      (fun target => (config.val target).val.direct = true) =
    selectionSize (layerNextTargetListing cones secondFrees secondSelected).elements
      (fun target => (((layerRelevantNextConfigurationLabels labels first second same
        firstSelected secondSelected marks).forward config).val target).val.direct = true) := by
  apply selection_size_marked_relabel _ _ (layerSelectedFreeLabels labels firstSelected secondSelected marks)
  intro target
  rw [layer_relevant_next_configuration_direct]

theorem layer_relevant_new_nonreturn_degree (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (config : LayerGoodNextConfiguration first firstSelected) (f : F) :
    layerFreshFreeDegree cones firstFrees first firstSelected config f =
      layerFreshFreeDegree cones secondFrees second secondSelected
        ((layerRelevantNextConfigurationLabels labels first second same firstSelected secondSelected marks).forward config)
        (labels.forward f) := by
  apply selection_size_marked_relabel _ _ (layerSelectedFreeLabels labels firstSelected secondSelected marks)
  intro target
  exact and_congr (layer_relevant_physical_target labels first second same target.val)
    (layer_relevant_next_configuration_free_edge labels first second same firstSelected secondSelected marks config target f)

theorem layer_relevant_new_return_shot_count (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (config : LayerGoodNextConfiguration first firstSelected) (f r : F) :
    layerFreshReturnShotCount cones firstFrees first firstSelected config f r =
      layerFreshReturnShotCount cones secondFrees second secondSelected
        ((layerRelevantNextConfigurationLabels labels first second same firstSelected secondSelected marks).forward config)
        (labels.forward f) (labels.forward r) := by
  apply selection_size_marked_relabel _ _ (layerSelectedFreeLabels labels firstSelected secondSelected marks)
  intro target
  exact and_congr (layer_cohort_return_target labels target.val r)
    (layer_relevant_next_configuration_free_edge labels first second same firstSelected secondSelected marks config target f)

theorem layer_relevant_new_return_direct_count (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (config : LayerGoodNextConfiguration first firstSelected) (r : F) :
    selectionSize (layerNextTargetListing cones firstFrees firstSelected).elements
      (fun target => target.val = .inr r ∧ (config.val target).val.direct = true) =
    selectionSize (layerNextTargetListing cones secondFrees secondSelected).elements
      (fun target => target.val = .inr (labels.forward r) ∧
        (((layerRelevantNextConfigurationLabels labels first second same
          firstSelected secondSelected marks).forward config).val target).val.direct = true) := by
  apply selection_size_marked_relabel _ _ (layerSelectedFreeLabels labels firstSelected secondSelected marks)
  intro target
  apply and_congr (layer_cohort_return_target labels target.val r)
  rw [layer_relevant_next_configuration_direct]

theorem layer_relevant_next_direct_increment (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second) (selected : LayerNextSelection first)
    (config : LayerGoodNextConfiguration first selected.val) :
    layerNextDirectIncrement cones firstFrees first selected config =
      layerNextDirectIncrement cones secondFrees second
        ((layerRelevantNextSelectionLabels labels first second same).forward selected)
        ((layerRelevantSelectionConfigurationLabels labels first second same selected).forward config) :=
  layer_relevant_new_direct_count cones firstFrees secondFrees labels first second same selected.val
    ((layerRelevantNextSelectionLabels labels first second same).forward selected).val
    (layer_relevant_next_selection_mark labels first second same selected) config

theorem layer_relevant_next_return_direct_increment (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second) (selected : LayerNextSelection first)
    (config : LayerGoodNextConfiguration first selected.val) :
    layerNextReturnDirectIncrement cones firstFrees first selected config =
      layerNextReturnDirectIncrement cones secondFrees second
        ((layerRelevantNextSelectionLabels labels first second same).forward selected)
        ((layerRelevantSelectionConfigurationLabels labels first second same selected).forward config) := by
  have retSame := layer_relevant_return_option labels first second same
  cases ret : first.ret with
  | none => simp [layerNextReturnDirectIncrement, ret, retSame]
  | some r =>
    rw [ret] at retSame
    simp only [Option.map_some] at retSame
    unfold layerNextReturnDirectIncrement
    rw [ret, retSame]
    exact layer_relevant_new_return_direct_count cones firstFrees secondFrees labels first second same selected.val
      ((layerRelevantNextSelectionLabels labels first second same).forward selected).val
      (layer_relevant_next_selection_mark labels first second same selected) config r

theorem layer_relevant_next_return_shot_increment (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second) (selected : LayerNextSelection first)
    (config : LayerGoodNextConfiguration first selected.val) (f : F) :
    layerNextReturnShotIncrement cones firstFrees first selected config f =
      layerNextReturnShotIncrement cones secondFrees second
        ((layerRelevantNextSelectionLabels labels first second same).forward selected)
        ((layerRelevantSelectionConfigurationLabels labels first second same selected).forward config) (labels.forward f) := by
  have retSame := layer_relevant_return_option labels first second same
  cases ret : first.ret with
  | none => simp [layerNextReturnShotIncrement, ret, retSame]
  | some r =>
    rw [ret] at retSame
    simp only [Option.map_some] at retSame
    unfold layerNextReturnShotIncrement
    rw [ret, retSame]
    exact layer_relevant_new_return_shot_count cones firstFrees secondFrees labels first second same selected.val
      ((layerRelevantNextSelectionLabels labels first second same).forward selected).val
      (layer_relevant_next_selection_mark labels first second same selected) config f r

end ReducibleFlow.Formal


