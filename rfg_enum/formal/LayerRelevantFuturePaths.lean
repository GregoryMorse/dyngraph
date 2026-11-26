module
public import LayerRelevantStateTransport
public import LayerFuturePaths

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F G : Type w}

open Classical

theorem layer_selection_successor_zero (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (node : Sum C F) :
    (layerSelectionSuccessor plan selected).position node = 0 ↔
      ¬ selected.val node ∧ plan.position node = 0 := by
  by_cases hit : selected.val node
  · have position := layer_prefix_next_selected_position plan selected.val
      selected.property.1 selected.property.2.1 node hit
    change (layerPrefixNextPlan plan selected.val selected.property.1 selected.property.2.1).position node = 0 ↔ _
    rw [position]
    simp [hit]
  · change layerPlacementNextPosition plan.position plan.depth selected.val node = 0 ↔ _
    simp [layerPlacementNextPosition, hit]

/-- Relevant correspondence survives every actual nonempty layer. In
particular, a previously placed virtual return need not preserve whether
it was in the immediately previous or an older layer. -/
theorem layer_relevant_state_successor (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second) (selected : LayerNextSelection first) :
    LayerRelevantStateMatch labels (layerSelectionSuccessor first selected)
      (layerSelectionSuccessor second ((layerRelevantNextSelectionLabels labels first second same).forward selected)) where
  focus := same.focus
  cones := by
    intro c
    dsimp only [layerSelectionSuccessor]
    rw [layer_placement_cohort_next, layer_placement_cohort_next, same.cones]
    have selectedEq :
        ((layerRelevantNextSelectionLabels labels first second same).forward selected).val (.inl c) =
          selected.val (.inl c) :=
      propext (layer_relevant_next_selection_mark labels first second same selected (.inl c))
    rw [selectedEq]
  physicalFrees := by
    intro f physical
    change first.ret ≠ some f at physical
    dsimp only [layerSelectionSuccessor]
    rw [layer_placement_cohort_next, layer_placement_cohort_next, same.physicalFrees f physical]
    have selectedEq :
        ((layerRelevantNextSelectionLabels labels first second same).forward selected).val (.inr (labels.forward f)) =
          selected.val (.inr f) :=
      propext (layer_relevant_next_selection_mark labels first second same selected (.inr f))
    rw [selectedEq]
  returnNode := same.returnNode
  returnUnplaced := by
    intro f virtual
    rw [layer_selection_successor_zero, layer_selection_successor_zero]
    exact and_congr (not_congr (layer_relevant_next_selection_mark labels first second same selected (.inr f)))
      (same.returnUnplaced f virtual)
  firstLayer := by
    change second.depth + 1 = 0 ↔ first.depth + 1 = 0
    omega

theorem layer_relevant_all_placed (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second) :
    (∀ node, 0 < second.position node) ↔ ∀ node, 0 < first.position node := by
  constructor
  · intro allPlaced node
    exact (layer_relevant_state_active labels first second same node).mp (allPlaced _)
  · intro allPlaced node
    have positive := (layer_relevant_state_active labels first second same
      ((layerFreeNodeLabels labels).backward node)).mpr (allPlaced _)
    rw [(layerFreeNodeLabels labels).right_inverse] at positive
    exact positive

def layerRelevantCompletedPlacementLabels (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second) :
    LabelIso (LayerCompletedPlacement first) (LayerCompletedPlacement second) where
  forward token := ⟨PUnit.unit, (layer_relevant_all_placed labels first second same).mpr token.property⟩
  backward token := ⟨PUnit.unit, (layer_relevant_all_placed labels first second same).mp token.property⟩
  left_inverse token := Subtype.ext (by cases token.val; rfl)
  right_inverse token := Subtype.ext (by cases token.val; rfl)

/-- A literal bijection of all complete future layer/edge histories,
including termination, under the weaker physical-plus-return-status
correspondence. No equality of future counts is assumed. -/
noncomputable def layerRelevantFuturePathLabels (labels : LabelIso F G) :
    (layers : Nat) → (first : LayerPrefixPlan C F) → (second : LayerPrefixPlan C G) →
      LayerRelevantStateMatch labels first second → LabelIso (LayerFuturePath first layers) (LayerFuturePath second layers)
  | 0, first, second, same => layerRelevantCompletedPlacementLabels labels first second same
  | layers + 1, first, second, same =>
      (sigmaFiberwiseLabels _ _ (fun selected : LayerNextSelection first =>
        productTransportLabels
          (layerRelevantNextConfigurationLabels labels first second same selected.val
            ((layerRelevantNextSelectionLabels labels first second same).forward selected).val
            (layer_relevant_next_selection_mark labels first second same selected))
          (layerRelevantFuturePathLabels labels layers (layerSelectionSuccessor first selected)
            (layerSelectionSuccessor second ((layerRelevantNextSelectionLabels labels first second same).forward selected))
            (layer_relevant_state_successor labels first second same selected)))).trans
        (dependentSigmaReindexLabels (layerRelevantNextSelectionLabels labels first second same)
          (fun selected => LayerGoodNextConfiguration second selected.val ×
            LayerFuturePath (layerSelectionSuccessor second selected) layers))

theorem layer_relevant_future_path_count (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second) (layers : Nat) :
    finiteCardinality ⟨layerFuturePathListing cones firstFrees first layers⟩ =
      finiteCardinality ⟨layerFuturePathListing cones secondFrees second layers⟩ :=
  cardinality_bijection _ _ (layerRelevantFuturePathLabels labels layers first second same).forward
    (layerRelevantFuturePathLabels labels layers first second same).backward
    (layerRelevantFuturePathLabels labels layers first second same).left_inverse
    (layerRelevantFuturePathLabels labels layers first second same).right_inverse

theorem layer_relevant_future_path_weighted_sum (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second) (layers : Nat)
    (weight : LayerFuturePath second layers → Int) :
    ((layerFuturePathListing cones firstFrees first layers).elements.map
      (fun path => weight ((layerRelevantFuturePathLabels labels layers first second same).forward path))).sum =
        ((layerFuturePathListing cones secondFrees second layers).elements.map weight).sum :=
  weighted_sum_relabel_integer _ _ (layerRelevantFuturePathLabels labels layers first second same) _ weight (fun _ => rfl)

end ReducibleFlow.Formal

