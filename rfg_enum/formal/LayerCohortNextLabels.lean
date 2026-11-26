module
public import LayerCohortState
public import LayerConfigurationFreeRelabeling
public import LayerPrefixConfigurationExtension
public import ColoredLabelIsomorphisms

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {C : Type u} {F : Type w} {G : Type z}

open Classical

theorem layer_cohort_next_profile_match (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) (node : Sum C F) :
    LayerProfileFreeMatch labels (layerNextIncomingProfile first node)
      (layerNextIncomingProfile second ((layerFreeNodeLabels labels).forward node)) where
  forced := by
    intro c
    cases node with
    | inl target =>
      change second.focus c = some target ↔ first.focus c = some target
      rw [same.focus]
    | inr target => rfl
  previousCones := fun c => layer_cohort_state_previous labels first second same (.inl c)
  previousFrees := fun f => layer_cohort_state_previous labels first second same (.inr f)
  eligibleFrees := by
    intro f
    change (0 < second.position (.inr (labels.forward f)) ∧ second.ret ≠ some (labels.forward f)) ↔
      (0 < first.position (.inr f) ∧ first.ret ≠ some f)
    exact and_congr (layer_cohort_state_active labels first second same (.inr f))
      (not_congr (same.returnNode f))
  firstLayer := by
    simp only [layerNextIncomingProfile, same.firstLayer]

def layerSelectedFreeLabels (labels : LabelIso F G)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node) :
    LabelIso {node : Sum C F // firstSelected node} {node : Sum C G // secondSelected node} :=
  markedSubtypeLabels (layerFreeNodeLabels labels) firstSelected secondSelected marks

/-- A cohort-preserving renaming gives a literal bijection of actual
next-layer incoming configurations, even when older ranks differ. -/
noncomputable def layerCohortNextConfigurationLabels (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node) :
    LabelIso (LayerGoodNextConfiguration first firstSelected)
      (LayerGoodNextConfiguration second secondSelected) :=
  (layerGoodFreeConfigurationLabels labels (LayerNextProfiles first firstSelected)
    (fun target => LayerNextProfiles second secondSelected
      ((layerSelectedFreeLabels labels firstSelected secondSelected marks).forward target))
    (fun target => layer_cohort_next_profile_match labels first second same target.val)).trans
      (layerGoodConfigurationTargetLabels
        (layerSelectedFreeLabels labels firstSelected secondSelected marks)
        (fun target => LayerNextProfiles second secondSelected
          ((layerSelectedFreeLabels labels firstSelected secondSelected marks).forward target))
        (LayerNextProfiles second secondSelected) (fun _ => rfl))

theorem layer_cohort_next_configuration_count (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node) :
    finiteCardinality ⟨layerGoodConfigurationListing (layerNextTargetListing cones firstFrees firstSelected)
      firstFrees (LayerNextProfiles first firstSelected)⟩ =
      finiteCardinality ⟨layerGoodConfigurationListing (layerNextTargetListing cones secondFrees secondSelected)
        secondFrees (LayerNextProfiles second secondSelected)⟩ :=
  cardinality_bijection _ _ (layerCohortNextConfigurationLabels labels first second same
    firstSelected secondSelected marks).forward
    (layerCohortNextConfigurationLabels labels first second same firstSelected secondSelected marks).backward
    (layerCohortNextConfigurationLabels labels first second same firstSelected secondSelected marks).left_inverse
    (layerCohortNextConfigurationLabels labels first second same firstSelected secondSelected marks).right_inverse

theorem layer_cohort_next_configuration_weighted_sum (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (weight : LayerGoodNextConfiguration second secondSelected → Int) :
    ((layerGoodConfigurationListing (layerNextTargetListing cones firstFrees firstSelected)
      firstFrees (LayerNextProfiles first firstSelected)).elements.map (fun config =>
        weight ((layerCohortNextConfigurationLabels labels first second same
          firstSelected secondSelected marks).forward config))).sum =
      ((layerGoodConfigurationListing (layerNextTargetListing cones secondFrees secondSelected)
        secondFrees (LayerNextProfiles second secondSelected)).elements.map weight).sum :=
  weighted_sum_relabel_integer _ _ (layerCohortNextConfigurationLabels labels first second same
    firstSelected secondSelected marks) _ weight (fun _ => rfl)

theorem layer_cohort_selection_unplaced_transport (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (unplaced : ∀ node, firstSelected node → first.position node = 0) :
    ∀ node, secondSelected node → second.position node = 0 := by
  intro node chosen
  have carried := marks ((layerFreeNodeLabels labels).backward node)
  rw [(layerFreeNodeLabels labels).right_inverse] at carried
  have zero := unplaced _ (carried.mp chosen)
  have active := (layer_cohort_state_unplaced labels first second same
    ((layerFreeNodeLabels labels).backward node)).mpr zero
  rw [(layerFreeNodeLabels labels).right_inverse] at active
  exact active

theorem layer_cohort_selection_focus_ready (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node) :
    LayerNextFocusReady second secondSelected ↔ LayerNextFocusReady first firstSelected := by
  constructor
  · intro ready a c edge chosen
    have secondEdge : second.focus a = some c := (same.focus a).trans edge
    have selected := (marks (.inl c)).mpr chosen
    exact (layer_cohort_state_active labels first second same (.inl a)).mp (ready a c secondEdge selected)
  · intro ready a c edge chosen
    have firstEdge : first.focus a = some c := (same.focus a).symm.trans edge
    have selected := (marks (.inl c)).mp chosen
    exact (layer_cohort_state_active labels first second same (.inl a)).mpr (ready a c firstEdge selected)

noncomputable def layerFreeCohortTag (plan : LayerPrefixPlan C F) (f : F) : LayerPlacementCohort × Bool :=
  (layerPlacementCohort plan (.inr f), decide (plan.ret = some f))

/-- Equal cohort/return populations produce the free-label bijection
used in the concrete transition equivalence. Older absolute ranks need
not be equal, and no future-count equality is assumed. -/
noncomputable def equalLayerCohortPopulationLabels (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (focus : ∀ c, second.focus c = first.focus c)
    (cones : ∀ c, layerPlacementCohort second (.inl c) = layerPlacementCohort first (.inl c))
    (initial : second.depth = 0 ↔ first.depth = 0)
    (same : ∀ tag, (tagFiberListing firstFrees (layerFreeCohortTag first) tag).elements.length =
      (tagFiberListing secondFrees (layerFreeCohortTag second) tag).elements.length) :
    {labels : LabelIso F G // LayerCohortStateMatch labels first second} := by
  let colored := equalColorSizeLabels firstFrees secondFrees (layerFreeCohortTag first)
    (layerFreeCohortTag second) same
  refine ⟨colored.val, focus, ?_, ?_, initial⟩
  · intro node
    cases node with
    | inl c => exact cones c
    | inr f => exact congrArg Prod.fst (colored.property f)
  · intro f
    have bit := congrArg Prod.snd (colored.property f)
    change decide (second.ret = some (colored.val.forward f)) = decide (first.ret = some f) at bit
    constructor
    · intro hit
      exact of_decide_eq_true (bit.symm.trans (decide_eq_true hit))
    · intro hit
      exact of_decide_eq_true (bit.trans (decide_eq_true hit))

end ReducibleFlow.Formal


