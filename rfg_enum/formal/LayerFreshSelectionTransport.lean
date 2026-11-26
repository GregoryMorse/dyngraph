module
public import LayerFreshSelectionFamily
public import SubsetSizePermutations
public import LayerSignedStepTransport
public import LayerSupportedDegreeCells

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

noncomputable def layerFreshSelectionLabels (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (actual : LayerFreshSelectionFamily frees plan base) : LabelIso F F :=
  extendSubtypePermutation (LayerFreshAllowed plan)
    (equalSizeSubsetLabels (layerUnplacedFreeListing frees plan)
      (fun f => base.val (.inr f.val)) (fun f => actual.val.val (.inr f.val)) actual.property.2.2.symm).val

theorem layer_fresh_selection_labels_inside (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (actual : LayerFreshSelectionFamily frees plan base)
    (f : F) (inside : LayerFreshAllowed plan f) :
    LayerFreshAllowed plan ((layerFreshSelectionLabels frees plan base actual).forward f) :=
  (extend_subtype_permutation_membership (LayerFreshAllowed plan) _ f).mpr inside

theorem layer_fresh_selection_labels_outside (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (actual : LayerFreshSelectionFamily frees plan base)
    (f : F) (outside : ¬ LayerFreshAllowed plan f) :
    (layerFreshSelectionLabels frees plan base actual).forward f = f :=
  extend_subtype_permutation_outside (LayerFreshAllowed plan) _ f outside

theorem layer_fresh_selection_labels_state (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (actual : LayerFreshSelectionFamily frees plan base) :
    LayerCohortStateMatch (layerFreshSelectionLabels frees plan base actual) plan plan where
  focus := fun _ => rfl
  cohorts := by
    intro node
    cases node with
    | inl _ => rfl
    | inr f =>
      change layerPlacementCohort plan (.inr ((layerFreshSelectionLabels frees plan base actual).forward f)) =
        layerPlacementCohort plan (.inr f)
      by_cases inside : LayerFreshAllowed plan f
      · have carried := layer_fresh_selection_labels_inside frees plan base actual f inside
        simp only [layerPlacementCohort, inside.1, carried.1, if_pos]
      · rw [layer_fresh_selection_labels_outside frees plan base actual f inside]
  returnNode := by
    intro f
    by_cases inside : LayerFreshAllowed plan f
    · have carried := layer_fresh_selection_labels_inside frees plan base actual f inside
      exact ⟨fun named => False.elim (carried.2 named), fun named => False.elim (inside.2 named)⟩
    · rw [layer_fresh_selection_labels_outside frees plan base actual f inside]
  firstLayer := Iff.rfl

theorem layer_fresh_selection_labels_mark (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (actual : LayerFreshSelectionFamily frees plan base)
    (node : Sum C F) :
    actual.val.val ((layerFreeNodeLabels (layerFreshSelectionLabels frees plan base actual)).forward node) ↔
      base.val node := by
  cases node with
  | inl c => exact actual.property.1 c
  | inr f =>
    change actual.val.val (.inr ((layerFreshSelectionLabels frees plan base actual).forward f)) ↔ base.val (.inr f)
    by_cases inside : LayerFreshAllowed plan f
    · let labels := equalSizeSubsetLabels (layerUnplacedFreeListing frees plan)
        (fun f => base.val (.inr f.val)) (fun f => actual.val.val (.inr f.val)) actual.property.2.2.symm
      change actual.val.val (.inr ((extendSubtypePermutation (LayerFreshAllowed plan) labels.val).forward f)) ↔ _
      rw [extend_subtype_permutation_inside (LayerFreshAllowed plan) labels.val f inside]
      exact labels.property ⟨f, inside⟩
    · rw [layer_fresh_selection_labels_outside frees plan base actual f inside]
      by_cases named : plan.ret = some f
      · exact actual.property.2.1 f named
      · have nonzero : plan.position (.inr f) ≠ 0 := fun zero => inside ⟨zero, named⟩
        exact ⟨fun chosen => False.elim (nonzero (actual.val.property.1 (.inr f) chosen)),
          fun chosen => False.elim (nonzero (base.property.1 (.inr f) chosen))⟩

theorem layer_fresh_selection_labels_next (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (actual : LayerFreshSelectionFamily frees plan base) :
    (layerNextSelectionLabels (layerFreshSelectionLabels frees plan base actual) plan plan
      (layer_fresh_selection_labels_state frees plan base actual)).forward base = actual.val := by
  apply Subtype.ext
  funext node
  apply propext
  change base.val ((layerFreeNodeLabels (layerFreshSelectionLabels frees plan base actual)).backward node) ↔
    actual.val.val node
  have marked := layer_fresh_selection_labels_mark frees plan base actual
    ((layerFreeNodeLabels (layerFreshSelectionLabels frees plan base actual)).backward node)
  rw [(layerFreeNodeLabels (layerFreshSelectionLabels frees plan base actual)).right_inverse] at marked
  exact marked.symm

theorem layer_fresh_selection_values_match (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (actual : LayerFreshSelectionFamily frees plan base)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old) :
    LayerTrackedValuesMatch (layerFreshSelectionLabels frees plan base actual) old old where
  direct := rfl
  returnDirect := rfl
  degree := by
    intro f
    by_cases inside : LayerFreshAllowed plan f
    · have carried := layer_fresh_selection_labels_inside frees plan base actual f inside
      rw [(idle _ (Or.inl carried.1)).1, (idle f (Or.inl inside.1)).1]
    · rw [layer_fresh_selection_labels_outside frees plan base actual f inside]
  returnShots := by
    intro f
    by_cases inside : LayerFreshAllowed plan f
    · have carried := layer_fresh_selection_labels_inside frees plan base actual f inside
      rw [(idle _ (Or.inl carried.1)).2, (idle f (Or.inl inside.1)).2]
    · rw [layer_fresh_selection_labels_outside frees plan base actual f inside]

/-- All k_f-subsets in the fixed cone/return fiber have the same actual
signed plain continuation, proved by a source-label permutation. -/
theorem layer_fresh_selection_plain_step (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (base : LayerNextSelection plan)
    (actual : LayerFreshSelectionFamily frees plan base)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool) :
    layerFuturePlainSignedStep cones frees layers plan base old key =
      layerFuturePlainSignedStep cones frees layers plan actual.val old key := by
  have tracked := layer_fresh_selection_values_match frees plan base actual old idle
  have plain : LayerPlainValuesMatch frees frees (layerFreshSelectionLabels frees plan base actual) old old :=
    ⟨rfl, rfl, rfl, fun f => congrArg layerDegreePositiveBit (tracked.degree f)⟩
  have transported := layer_plain_signed_step_transport cones frees frees
    (layerFreshSelectionLabels frees plan base actual) layers plan plan
    (layer_fresh_selection_labels_state frees plan base actual) base old old plain key
  rw [layer_fresh_selection_labels_next] at transported
  exact transported

theorem layer_fresh_selection_refined_step (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (base : LayerNextSelection plan)
    (actual : LayerFreshSelectionFamily frees plan base)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedSignedStep cones frees layers plan base old key histogram =
      layerFutureRefinedSignedStep cones frees layers plan actual.val old key histogram := by
  have transported := layer_refined_signed_step_transport cones frees frees
    (layerFreshSelectionLabels frees plan base actual) layers plan plan
    (layer_fresh_selection_labels_state frees plan base actual) base old old
    (layer_fresh_selection_values_match frees plan base actual old idle) key histogram
  rw [layer_fresh_selection_labels_next] at transported
  exact transported

end ReducibleFlow.Formal

