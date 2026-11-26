module
public import LayerCohortNextLabels
public import LayerPrefixExtensionKeys

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z v
variable {C : Type u} {F : Type w} {G : Type z} {I : Type v}

open Classical

theorem layer_cohort_configuration_direct_bit (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (config : LayerGoodNextConfiguration first firstSelected)
    (target : {node : Sum C F // firstSelected node}) :
    (((layerCohortNextConfigurationLabels labels first second same firstSelected secondSelected marks).forward config).val
      ((layerSelectedFreeLabels labels firstSelected secondSelected marks).forward target)).val.direct =
        (config.val target).val.direct := by
  change (config.val ((layerSelectedFreeLabels labels firstSelected secondSelected marks).backward
    ((layerSelectedFreeLabels labels firstSelected secondSelected marks).forward target))).val.direct = _
  rw [(layerSelectedFreeLabels labels firstSelected secondSelected marks).left_inverse]

theorem layer_cohort_configuration_free_edge (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (config : LayerGoodNextConfiguration first firstSelected)
    (target : {node : Sum C F // firstSelected node}) (f : F) :
    (((layerCohortNextConfigurationLabels labels first second same firstSelected secondSelected marks).forward config).val
      ((layerSelectedFreeLabels labels firstSelected secondSelected marks).forward target)).val.freeSources (labels.forward f) ↔
        (config.val target).val.freeSources f := by
  change (config.val ((layerSelectedFreeLabels labels firstSelected secondSelected marks).backward
    ((layerSelectedFreeLabels labels firstSelected secondSelected marks).forward target))).val.freeSources
      (labels.backward (labels.forward f)) ↔ _
  rw [(layerSelectedFreeLabels labels firstSelected secondSelected marks).left_inverse, labels.left_inverse]

theorem layer_cohort_physical_target (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) (node : Sum C F) :
    LevelPhysicalNode second.ret ((layerFreeNodeLabels labels).forward node) ↔ LevelPhysicalNode first.ret node := by
  cases node with
  | inl c => rfl
  | inr f => exact not_congr (same.returnNode f)

theorem layer_cohort_return_target (labels : LabelIso F G) (node : Sum C F) (r : F) :
    (layerFreeNodeLabels labels).forward node = .inr (labels.forward r) ↔ node = .inr r :=
  ⟨fun equal => label_iso_injective (layerFreeNodeLabels labels) equal,
    fun equal => congrArg (layerFreeNodeLabels labels).forward equal⟩

theorem layer_cohort_new_direct_count (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (config : LayerGoodNextConfiguration first firstSelected) :
    selectionSize (layerNextTargetListing cones firstFrees firstSelected).elements
      (fun target => (config.val target).val.direct = true) =
    selectionSize (layerNextTargetListing cones secondFrees secondSelected).elements
      (fun target => (((layerCohortNextConfigurationLabels labels first second same
        firstSelected secondSelected marks).forward config).val target).val.direct = true) := by
  apply selection_size_marked_relabel _ _ (layerSelectedFreeLabels labels firstSelected secondSelected marks)
  intro target
  rw [layer_cohort_configuration_direct_bit]

theorem layer_cohort_new_nonreturn_degree (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (config : LayerGoodNextConfiguration first firstSelected) (f : F) :
    selectionSize (layerNextTargetListing cones firstFrees firstSelected).elements
      (fun target => LevelPhysicalNode first.ret target.val ∧ (config.val target).val.freeSources f) =
    selectionSize (layerNextTargetListing cones secondFrees secondSelected).elements
      (fun target => LevelPhysicalNode second.ret target.val ∧
        (((layerCohortNextConfigurationLabels labels first second same
          firstSelected secondSelected marks).forward config).val target).val.freeSources (labels.forward f)) := by
  apply selection_size_marked_relabel _ _ (layerSelectedFreeLabels labels firstSelected secondSelected marks)
  intro target
  exact and_congr (layer_cohort_physical_target labels first second same target.val)
    (layer_cohort_configuration_free_edge labels first second same firstSelected secondSelected marks config target f)

theorem layer_cohort_new_return_shot_count (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (config : LayerGoodNextConfiguration first firstSelected) (f r : F) :
    selectionSize (layerNextTargetListing cones firstFrees firstSelected).elements
      (fun target => target.val = .inr r ∧ (config.val target).val.freeSources f) =
    selectionSize (layerNextTargetListing cones secondFrees secondSelected).elements
      (fun target => target.val = .inr (labels.forward r) ∧
        (((layerCohortNextConfigurationLabels labels first second same
          firstSelected secondSelected marks).forward config).val target).val.freeSources (labels.forward f)) := by
  apply selection_size_marked_relabel _ _ (layerSelectedFreeLabels labels firstSelected secondSelected marks)
  intro target
  exact and_congr (layer_cohort_return_target labels target.val r)
    (layer_cohort_configuration_free_edge labels first second same firstSelected secondSelected marks config target f)

theorem layer_cohort_new_return_direct_count (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (config : LayerGoodNextConfiguration first firstSelected) (r : F) :
    selectionSize (layerNextTargetListing cones firstFrees firstSelected).elements
      (fun target => target.val = .inr r ∧ (config.val target).val.direct = true) =
    selectionSize (layerNextTargetListing cones secondFrees secondSelected).elements
      (fun target => target.val = .inr (labels.forward r) ∧
        (((layerCohortNextConfigurationLabels labels first second same
          firstSelected secondSelected marks).forward config).val target).val.direct = true) := by
  apply selection_size_marked_relabel _ _ (layerSelectedFreeLabels labels firstSelected secondSelected marks)
  intro target
  apply and_congr (layer_cohort_return_target labels target.val r)
  rw [layer_cohort_configuration_direct_bit]

noncomputable def layerFreeCohortValueTag (plan : LayerPrefixPlan C F) (value : F → I) (f : F) :=
  (layerFreeCohortTag plan f, value f)

/-- Equal populations of cohort, return marker and tracked class give
a concrete bijection preserving all three, for Boolean plain classes
or actual refined degree/return-bit classes alike. -/
noncomputable def equalLayerCohortValuePopulationLabels (firstFrees : FiniteListing F)
    (secondFrees : FiniteListing G) (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (firstValue : F → I) (secondValue : G → I)
    (focus : ∀ c, second.focus c = first.focus c)
    (cones : ∀ c, layerPlacementCohort second (.inl c) = layerPlacementCohort first (.inl c))
    (initial : second.depth = 0 ↔ first.depth = 0)
    (same : ∀ tag, (tagFiberListing firstFrees (layerFreeCohortValueTag first firstValue) tag).elements.length =
      (tagFiberListing secondFrees (layerFreeCohortValueTag second secondValue) tag).elements.length) :
    {labels : LabelIso F G // LayerCohortStateMatch labels first second ∧
      ∀ f, secondValue (labels.forward f) = firstValue f} := by
  let colored := equalColorSizeLabels firstFrees secondFrees (layerFreeCohortValueTag first firstValue)
    (layerFreeCohortValueTag second secondValue) same
  refine ⟨colored.val, ⟨focus, ?_, ?_, initial⟩, ?_⟩
  · intro node
    cases node with
    | inl c => exact cones c
    | inr f => exact congrArg (fun tag => tag.fst.fst) (colored.property f)
  · intro f
    have bit := congrArg (fun tag => tag.fst.snd) (colored.property f)
    change decide (second.ret = some (colored.val.forward f)) = decide (first.ret = some f) at bit
    constructor
    · intro hit
      exact of_decide_eq_true (bit.symm.trans (decide_eq_true hit))
    · intro hit
      exact of_decide_eq_true (bit.trans (decide_eq_true hit))
  · intro f
    exact congrArg Prod.snd (colored.property f)

end ReducibleFlow.Formal


