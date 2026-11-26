module
public import LayerCohortKeyTransport
public import MassKernelRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {C : Type u} {F : Type w} {G : Type z}

open Classical

/-- An actual nonempty next layer, with literal placement and focus
readiness conditions, independent of any population recurrence. -/
def LayerNextSelectionSpec (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) : Prop :=
  (∀ node, selected node → plan.position node = 0) ∧
    LayerNextFocusReady plan selected ∧ (∃ node, selected node)

abbrev LayerNextSelection (plan : LayerPrefixPlan C F) :=
  {selected : Sum C F → Prop // LayerNextSelectionSpec plan selected}

noncomputable def layerNextSelectionListing (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) : FiniteListing (LayerNextSelection plan) :=
  subtypeListing (predicateListing (sumListing cones frees).elements (sumListing cones frees).complete) _

noncomputable def layerSelectionSuccessor (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) : LayerPrefixPlan C F :=
  layerPrefixNextPlan plan selected.val selected.property.1 selected.property.2.1

theorem layer_cohort_state_symm (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) :
    LayerCohortStateMatch labels.symm second first where
  focus := fun c => (same.focus c).symm
  cohorts := by
    intro node
    have carried := same.cohorts ((layerFreeNodeLabels labels).backward node)
    rw [(layerFreeNodeLabels labels).right_inverse] at carried
    exact carried.symm
  returnNode := by
    intro g
    have carried := same.returnNode (labels.backward g)
    rw [labels.right_inverse] at carried
    exact carried.symm
  firstLayer := same.firstLayer.symm

theorem layer_selection_transport_mark (labels : LabelIso F G)
    (selected : Sum C F → Prop) (node : Sum C F) :
    transportRetainedPredicate (layerFreeNodeLabels labels) selected
      ((layerFreeNodeLabels labels).forward node) ↔ selected node := by
  change selected ((layerFreeNodeLabels labels).backward
    ((layerFreeNodeLabels labels).forward node)) ↔ selected node
  rw [(layerFreeNodeLabels labels).left_inverse]

theorem layer_next_selection_spec_transport (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) (selected : Sum C F → Prop) :
    LayerNextSelectionSpec second (transportRetainedPredicate (layerFreeNodeLabels labels) selected) ↔
      LayerNextSelectionSpec first selected := by
  let carried := transportRetainedPredicate (layerFreeNodeLabels labels) selected
  have marks : ∀ node, carried ((layerFreeNodeLabels labels).forward node) ↔ selected node :=
    layer_selection_transport_mark labels selected
  constructor
  · rintro ⟨unplaced, ready, ⟨node, chosen⟩⟩
    refine ⟨?_, (layer_cohort_selection_focus_ready labels first second same selected carried marks).mp ready, ?_⟩
    · intro original selectedOriginal
      exact (layer_cohort_state_unplaced labels first second same original).mp
        (unplaced _ ((marks original).mpr selectedOriginal))
    · exact ⟨(layerFreeNodeLabels labels).backward node, chosen⟩
  · rintro ⟨unplaced, ready, ⟨node, chosen⟩⟩
    exact ⟨layer_cohort_selection_unplaced_transport labels first second same selected carried marks unplaced,
      (layer_cohort_selection_focus_ready labels first second same selected carried marks).mpr ready,
      ⟨(layerFreeNodeLabels labels).forward node, (marks node).mpr chosen⟩⟩

def layerNextSelectionLabels (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) :
    LabelIso (LayerNextSelection first) (LayerNextSelection second) :=
  markedSubtypeLabels (retainedPredicateLabels (layerFreeNodeLabels labels))
    (LayerNextSelectionSpec first) (LayerNextSelectionSpec second)
    (layer_next_selection_spec_transport labels first second same)

theorem layer_next_selection_labels_mark (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) (selected : LayerNextSelection first)
    (node : Sum C F) :
    ((layerNextSelectionLabels labels first second same).forward selected).val
      ((layerFreeNodeLabels labels).forward node) ↔ selected.val node :=
  layer_selection_transport_mark labels selected.val node

theorem layer_selection_successor_match (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) (selected : LayerNextSelection first) :
    LayerCohortStateMatch labels (layerSelectionSuccessor first selected)
      (layerSelectionSuccessor second ((layerNextSelectionLabels labels first second same).forward selected)) :=
  layer_cohort_state_next labels first second same selected.val
    ((layerNextSelectionLabels labels first second same).forward selected).val
    (layer_next_selection_labels_mark labels first second same selected)
    selected.property.1 ((layerNextSelectionLabels labels first second same).forward selected).property.1
    selected.property.2.1 ((layerNextSelectionLabels labels first second same).forward selected).property.2.1

noncomputable def layerSelectionConfigurationLabels (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) (selected : LayerNextSelection first) :
    LabelIso (LayerGoodNextConfiguration first selected.val)
      (LayerGoodNextConfiguration second ((layerNextSelectionLabels labels first second same).forward selected).val) :=
  layerCohortNextConfigurationLabels labels first second same selected.val
    ((layerNextSelectionLabels labels first second same).forward selected).val
    (layer_next_selection_labels_mark labels first second same selected)

abbrev LayerCompletedPlacement (plan : LayerPrefixPlan C F) :=
  {_token : PUnit.{max u w + 1} // ∀ node, 0 < plan.position node}

noncomputable def layerCompletedPlacementListing (plan : LayerPrefixPlan C F) :
    FiniteListing (LayerCompletedPlacement plan) :=
  subtypeListing ⟨[PUnit.unit], by simp, by intro token; cases token; simp⟩ _

theorem layer_cohort_all_placed_transport (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) :
    (∀ node, 0 < second.position node) ↔ (∀ node, 0 < first.position node) := by
  constructor
  · intro active node
    exact (layer_cohort_state_active labels first second same node).mp (active _)
  · intro active node
    have positive := (layer_cohort_state_active labels first second same
      ((layerFreeNodeLabels labels).backward node)).mpr (active _)
    rw [(layerFreeNodeLabels labels).right_inverse] at positive
    exact positive

def layerCompletedPlacementLabels (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) :
    LabelIso (LayerCompletedPlacement first) (LayerCompletedPlacement second) where
  forward token := ⟨PUnit.unit, (layer_cohort_all_placed_transport labels first second same).mpr token.property⟩
  backward token := ⟨PUnit.unit, (layer_cohort_all_placed_transport labels first second same).mp token.property⟩
  left_inverse token := Subtype.ext (by cases token.val; rfl)
  right_inverse token := Subtype.ext (by cases token.val; rfl)

end ReducibleFlow.Formal

