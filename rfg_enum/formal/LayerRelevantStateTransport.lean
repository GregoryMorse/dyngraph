module
public import LayerRelevantProfileTransport
public import LayerFutureSelections

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {C : Type u} {F : Type w} {G : Type z}

open Classical

/-- Cone and physical-free cohorts are relevant, but the optional return
needs only pending-versus-placed information. Its old placed rank is not
a source of physical edges or previous-layer coverage. -/
structure LayerRelevantStateMatch (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G) : Prop where
  focus : ∀ c, second.focus c = first.focus c
  cones : ∀ c, layerPlacementCohort second (.inl c) = layerPlacementCohort first (.inl c)
  physicalFrees : ∀ f, first.ret ≠ some f →
    layerPlacementCohort second (.inr (labels.forward f)) = layerPlacementCohort first (.inr f)
  returnNode : ∀ f, second.ret = some (labels.forward f) ↔ first.ret = some f
  returnUnplaced : ∀ f, first.ret = some f →
    (second.position (.inr (labels.forward f)) = 0 ↔ first.position (.inr f) = 0)
  firstLayer : second.depth = 0 ↔ first.depth = 0

theorem layer_relevant_state_unplaced (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second) (node : Sum C F) :
    second.position ((layerFreeNodeLabels labels).forward node) = 0 ↔ first.position node = 0 := by
  cases node with
  | inl c =>
    change second.position (.inl c) = 0 ↔ first.position (.inl c) = 0
    rw [← layer_placement_cohort_unplaced, same.cones, layer_placement_cohort_unplaced]
  | inr f =>
    change second.position (.inr (labels.forward f)) = 0 ↔ first.position (.inr f) = 0
    by_cases virtual : first.ret = some f
    · exact same.returnUnplaced f virtual
    · rw [← layer_placement_cohort_unplaced, same.physicalFrees f virtual, layer_placement_cohort_unplaced]

theorem layer_relevant_state_active (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second) (node : Sum C F) :
    0 < second.position ((layerFreeNodeLabels labels).forward node) ↔ 0 < first.position node := by
  have zero := layer_relevant_state_unplaced labels first second same node
  omega

theorem layer_relevant_next_profile_match (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second) (node : Sum C F) :
    LayerProfileRelevantFreeMatch labels (layerNextIncomingProfile first node)
      (layerNextIncomingProfile second ((layerFreeNodeLabels labels).forward node)) where
  forced := by
    intro c
    cases node with
    | inl target => change second.focus c = some target ↔ first.focus c = some target; rw [same.focus]
    | inr target => rfl
  previousCones := by
    intro c
    change (0 < second.position (.inl c) ∧ second.position (.inl c) = second.depth) ↔
      (0 < first.position (.inl c) ∧ first.position (.inl c) = first.depth)
    rw [← layer_placement_cohort_previous, same.cones, layer_placement_cohort_previous]
  previousEligibleFrees := by
    intro f
    change ((0 < second.position (.inr (labels.forward f)) ∧
      second.position (.inr (labels.forward f)) = second.depth) ∧
      (0 < second.position (.inr (labels.forward f)) ∧ second.ret ≠ some (labels.forward f))) ↔
        ((0 < first.position (.inr f) ∧ first.position (.inr f) = first.depth) ∧
          (0 < first.position (.inr f) ∧ first.ret ≠ some f))
    by_cases virtual : first.ret = some f
    · have secondVirtual := (same.returnNode f).mpr virtual
      simp [virtual, secondVirtual]
    · have secondPhysical : second.ret ≠ some (labels.forward f) := fun hit => virtual ((same.returnNode f).mp hit)
      rw [← layer_placement_cohort_previous, same.physicalFrees f virtual, layer_placement_cohort_previous]
      exact and_congr Iff.rfl (and_congr (layer_relevant_state_active labels first second same (.inr f))
        (not_congr (same.returnNode f)))
  eligibleFrees := by
    intro f
    exact and_congr (layer_relevant_state_active labels first second same (.inr f))
      (not_congr (same.returnNode f))
  firstLayer := by
    change decide (second.depth = 0) = decide (first.depth = 0)
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using same.firstLayer)

theorem layer_relevant_selection_focus_ready (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node) :
    LayerNextFocusReady second secondSelected ↔ LayerNextFocusReady first firstSelected := by
  constructor
  · intro ready a c edge chosen
    have secondEdge : second.focus a = some c := (same.focus a).trans edge
    exact (layer_relevant_state_active labels first second same (.inl a)).mp
      (ready a c secondEdge ((marks (.inl c)).mpr chosen))
  · intro ready a c edge chosen
    have firstEdge : first.focus a = some c := (same.focus a).symm.trans edge
    exact (layer_relevant_state_active labels first second same (.inl a)).mpr
      (ready a c firstEdge ((marks (.inl c)).mp chosen))

theorem layer_relevant_next_selection_spec (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second) (selected : Sum C F → Prop) :
    LayerNextSelectionSpec second (transportRetainedPredicate (layerFreeNodeLabels labels) selected) ↔
      LayerNextSelectionSpec first selected := by
  let carried := transportRetainedPredicate (layerFreeNodeLabels labels) selected
  have marks : ∀ node, carried ((layerFreeNodeLabels labels).forward node) ↔ selected node :=
    layer_selection_transport_mark labels selected
  constructor
  · rintro ⟨unplaced, ready, ⟨node, chosen⟩⟩
    refine ⟨?_, (layer_relevant_selection_focus_ready labels first second same selected carried marks).mp ready, ?_⟩
    · intro node hit
      exact (layer_relevant_state_unplaced labels first second same node).mp (unplaced _ ((marks node).mpr hit))
    · exact ⟨(layerFreeNodeLabels labels).backward node, chosen⟩
  · rintro ⟨unplaced, ready, ⟨node, chosen⟩⟩
    refine ⟨?_, (layer_relevant_selection_focus_ready labels first second same selected carried marks).mpr ready,
      ⟨(layerFreeNodeLabels labels).forward node, (marks node).mpr chosen⟩⟩
    intro node hit
    have original := marks ((layerFreeNodeLabels labels).backward node)
    rw [(layerFreeNodeLabels labels).right_inverse] at original
    have zero := (layer_relevant_state_unplaced labels first second same
      ((layerFreeNodeLabels labels).backward node)).mpr (unplaced _ (original.mp hit))
    rw [(layerFreeNodeLabels labels).right_inverse] at zero
    exact zero

def layerRelevantNextSelectionLabels (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second) :
    LabelIso (LayerNextSelection first) (LayerNextSelection second) :=
  markedSubtypeLabels (retainedPredicateLabels (layerFreeNodeLabels labels))
    (LayerNextSelectionSpec first) (LayerNextSelectionSpec second)
    (layer_relevant_next_selection_spec labels first second same)

theorem layer_relevant_next_selection_mark (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second) (selected : LayerNextSelection first)
    (node : Sum C F) :
    ((layerRelevantNextSelectionLabels labels first second same).forward selected).val
      ((layerFreeNodeLabels labels).forward node) ↔ selected.val node :=
  layer_selection_transport_mark labels selected.val node

noncomputable def layerRelevantNextConfigurationLabels (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node) :
    LabelIso (LayerGoodNextConfiguration first firstSelected) (LayerGoodNextConfiguration second secondSelected) :=
  (layerRelevantGoodFreeConfigurationLabels labels (LayerNextProfiles first firstSelected)
    (fun target => LayerNextProfiles second secondSelected
      ((layerSelectedFreeLabels labels firstSelected secondSelected marks).forward target))
    (fun target => layer_relevant_next_profile_match labels first second same target.val)).trans
      (layerGoodConfigurationTargetLabels
        (layerSelectedFreeLabels labels firstSelected secondSelected marks)
        (fun target => LayerNextProfiles second secondSelected
          ((layerSelectedFreeLabels labels firstSelected secondSelected marks).forward target))
        (LayerNextProfiles second secondSelected) (fun _ => rfl))

theorem layer_relevant_next_configuration_direct (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (config : LayerGoodNextConfiguration first firstSelected) (target : {node : Sum C F // firstSelected node}) :
    (((layerRelevantNextConfigurationLabels labels first second same firstSelected secondSelected marks).forward config).val
      ((layerSelectedFreeLabels labels firstSelected secondSelected marks).forward target)).val.direct =
        (config.val target).val.direct := by
  change (config.val ((layerSelectedFreeLabels labels firstSelected secondSelected marks).backward
    ((layerSelectedFreeLabels labels firstSelected secondSelected marks).forward target))).val.direct = _
  rw [(layerSelectedFreeLabels labels firstSelected secondSelected marks).left_inverse]

theorem layer_relevant_next_configuration_free_edge (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (config : LayerGoodNextConfiguration first firstSelected) (target : {node : Sum C F // firstSelected node}) (f : F) :
    (((layerRelevantNextConfigurationLabels labels first second same firstSelected secondSelected marks).forward config).val
      ((layerSelectedFreeLabels labels firstSelected secondSelected marks).forward target)).val.freeSources (labels.forward f) ↔
        (config.val target).val.freeSources f := by
  change (config.val ((layerSelectedFreeLabels labels firstSelected secondSelected marks).backward
    ((layerSelectedFreeLabels labels firstSelected secondSelected marks).forward target))).val.freeSources
      (labels.backward (labels.forward f)) ↔ _
  rw [(layerSelectedFreeLabels labels firstSelected secondSelected marks).left_inverse, labels.left_inverse]

end ReducibleFlow.Formal

