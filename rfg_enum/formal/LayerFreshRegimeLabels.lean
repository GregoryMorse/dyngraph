module
public import LayerRegimeBranchTransport
public import LayerFreshSelectionTransport
public import ColorPopulationVectors

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- The selected ordinary fresh frees. The virtual return is not one of
the four-class targets and retains its separately chosen regime. -/
abbrev LayerRegimeFreshAllowed (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (f : F) : Prop :=
  selected.val (.inr f) ∧ plan.ret ≠ some f

abbrev LayerRegimeFreshVertex (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :=
  {f : F // LayerRegimeFreshAllowed plan selected f}

noncomputable def layerRegimeFreshListing (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) : FiniteListing (LayerRegimeFreshVertex plan selected) :=
  subtypeListing frees (LayerRegimeFreshAllowed plan selected)

theorem layer_regime_fresh_listing_count (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) :
    (layerRegimeFreshListing frees plan selected).elements.length =
      selectionSize frees.elements (fun f => selected.val (.inr f) ∧ plan.ret ≠ some f) :=
  selection_size_listing frees (LayerRegimeFreshAllowed plan selected)

noncomputable def layerFreshRegimeLabels (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (first second : LayerRegimeFreshVertex plan selected → Bool × Bool)
    (same : colorPopulationVector (layerRegimeFreshListing frees plan selected) first =
      colorPopulationVector (layerRegimeFreshListing frees plan selected) second) : LabelIso F F :=
  extendSubtypePermutation (LayerRegimeFreshAllowed plan selected)
    (equalColorSizeLabels (layerRegimeFreshListing frees plan selected) (layerRegimeFreshListing frees plan selected)
      first second ((color_population_vector_eq_iff _ first second).mp same)).val

theorem layer_fresh_regime_labels_inside (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (first second : LayerRegimeFreshVertex plan selected → Bool × Bool)
    (same : colorPopulationVector (layerRegimeFreshListing frees plan selected) first =
      colorPopulationVector (layerRegimeFreshListing frees plan selected) second)
    (f : F) (inside : LayerRegimeFreshAllowed plan selected f) :
    LayerRegimeFreshAllowed plan selected ((layerFreshRegimeLabels frees plan selected first second same).forward f) :=
  (extend_subtype_permutation_membership (LayerRegimeFreshAllowed plan selected) _ f).mpr inside

theorem layer_fresh_regime_labels_outside (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (first second : LayerRegimeFreshVertex plan selected → Bool × Bool)
    (same : colorPopulationVector (layerRegimeFreshListing frees plan selected) first =
      colorPopulationVector (layerRegimeFreshListing frees plan selected) second)
    (f : F) (outside : ¬ LayerRegimeFreshAllowed plan selected f) :
    (layerFreshRegimeLabels frees plan selected first second same).forward f = f :=
  extend_subtype_permutation_outside (LayerRegimeFreshAllowed plan selected) _ f outside

theorem layer_fresh_regime_labels_code (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (first second : LayerRegimeFreshVertex plan selected → Bool × Bool)
    (same : colorPopulationVector (layerRegimeFreshListing frees plan selected) first =
      colorPopulationVector (layerRegimeFreshListing frees plan selected) second)
    (f : LayerRegimeFreshVertex plan selected) :
    second ⟨(layerFreshRegimeLabels frees plan selected first second same).forward f.val,
      layer_fresh_regime_labels_inside frees plan selected first second same f.val f.property⟩ = first f := by
  let colored := equalColorSizeLabels (layerRegimeFreshListing frees plan selected) (layerRegimeFreshListing frees plan selected)
    first second ((color_population_vector_eq_iff _ first second).mp same)
  have named : (⟨(layerFreshRegimeLabels frees plan selected first second same).forward f.val,
      layer_fresh_regime_labels_inside frees plan selected first second same f.val f.property⟩ :
      LayerRegimeFreshVertex plan selected) = colored.val.forward f := by
    apply Subtype.ext
    exact extend_subtype_permutation_inside (LayerRegimeFreshAllowed plan selected) colored.val f.val f.property
  exact (congrArg second named).trans (colored.property f)

theorem layer_fresh_regime_labels_state (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (first second : LayerRegimeFreshVertex plan selected → Bool × Bool)
    (same : colorPopulationVector (layerRegimeFreshListing frees plan selected) first =
      colorPopulationVector (layerRegimeFreshListing frees plan selected) second) :
    LayerCohortStateMatch (layerFreshRegimeLabels frees plan selected first second same) plan plan where
  focus := fun _ => rfl
  cohorts := by
    intro node
    cases node with
    | inl _ => rfl
    | inr f =>
      by_cases inside : LayerRegimeFreshAllowed plan selected f
      · have carried := layer_fresh_regime_labels_inside frees plan selected first second same f inside
        have before := selected.property.1 (.inr f) inside.1
        have after := selected.property.1 (.inr _) carried.1
        change layerPlacementCohort plan (.inr ((layerFreshRegimeLabels frees plan selected first second same).forward f)) =
          layerPlacementCohort plan (.inr f)
        simp only [layerPlacementCohort, before, after, if_pos]
      · change layerPlacementCohort plan (.inr ((layerFreshRegimeLabels frees plan selected first second same).forward f)) = _
        rw [layer_fresh_regime_labels_outside frees plan selected first second same f inside]
  returnNode := by
    intro f
    by_cases inside : LayerRegimeFreshAllowed plan selected f
    · have carried := layer_fresh_regime_labels_inside frees plan selected first second same f inside
      exact ⟨fun named => False.elim (carried.2 named), fun named => False.elim (inside.2 named)⟩
    · rw [layer_fresh_regime_labels_outside frees plan selected first second same f inside]
  firstLayer := Iff.rfl

theorem layer_fresh_regime_labels_mark (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (first second : LayerRegimeFreshVertex plan selected → Bool × Bool)
    (same : colorPopulationVector (layerRegimeFreshListing frees plan selected) first =
      colorPopulationVector (layerRegimeFreshListing frees plan selected) second)
    (node : Sum C F) :
    selected.val ((layerFreeNodeLabels (layerFreshRegimeLabels frees plan selected first second same)).forward node) ↔
      selected.val node := by
  cases node with
  | inl _ => rfl
  | inr f =>
    change selected.val (.inr ((layerFreshRegimeLabels frees plan selected first second same).forward f)) ↔ selected.val (.inr f)
    by_cases inside : LayerRegimeFreshAllowed plan selected f
    · have carried := layer_fresh_regime_labels_inside frees plan selected first second same f inside
      exact ⟨fun _ => inside.1, fun _ => carried.1⟩
    · rw [layer_fresh_regime_labels_outside frees plan selected first second same f inside]

theorem layer_fresh_regime_labels_values (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (first second : LayerRegimeFreshVertex plan selected → Bool × Bool)
    (same : colorPopulationVector (layerRegimeFreshListing frees plan selected) first =
      colorPopulationVector (layerRegimeFreshListing frees plan selected) second)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old) :
    LayerTrackedValuesMatch (layerFreshRegimeLabels frees plan selected first second same) old old where
  direct := rfl
  returnDirect := rfl
  degree := by
    intro f
    by_cases inside : LayerRegimeFreshAllowed plan selected f
    · have carried := layer_fresh_regime_labels_inside frees plan selected first second same f inside
      rw [(idle _ (Or.inl (selected.property.1 (.inr _) carried.1))).1,
        (idle f (Or.inl (selected.property.1 (.inr f) inside.1))).1]
    · rw [layer_fresh_regime_labels_outside frees plan selected first second same f inside]
  returnShots := by
    intro f
    by_cases inside : LayerRegimeFreshAllowed plan selected f
    · have carried := layer_fresh_regime_labels_inside frees plan selected first second same f inside
      rw [(idle _ (Or.inl (selected.property.1 (.inr _) carried.1))).2,
        (idle f (Or.inl (selected.property.1 (.inr f) inside.1))).2]
    · rw [layer_fresh_regime_labels_outside frees plan selected first second same f inside]

end ReducibleFlow.Formal

