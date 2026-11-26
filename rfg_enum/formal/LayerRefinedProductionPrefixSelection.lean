module
public import LayerRefinedProductionSupportedPrefix
public import LayerFreshSelectionQuotient

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem layer_refined_production_selection_previous_count (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :
    (layerRefinedProductionCohortSourceListing frees (layerSelectionSuccessor plan selected)
      .previous).elements.length =
      selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret ≠ some source) := by
  rw [layerRefinedProductionCohortSourceListing, selection_size_listing]
  have masks : LayerRefinedProductionCohortSource (layerSelectionSuccessor plan selected) .previous =
      (fun source => selected.val (.inr source) ∧ plan.ret ≠ some source) := by
    funext source
    apply propext
    exact ⟨fun hit => ⟨(layer_successor_previous_iff_selected plan selected source).mp hit.2, hit.1⟩,
      fun hit => ⟨hit.2, (layer_successor_previous_iff_selected plan selected source).mpr hit.1⟩⟩
  rw [masks]

theorem layer_refined_production_selection_unplaced_count (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :
    (layerRefinedProductionCohortSourceListing frees (layerSelectionSuccessor plan selected)
      .unplaced).elements.length =
      (layerRefinedProductionCohortSourceListing frees plan .unplaced).elements.length -
        selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret ≠ some source) := by
  rw [layerRefinedProductionCohortSourceListing, layerRefinedProductionCohortSourceListing,
    selection_size_listing, selection_size_listing]
  have split := selection_size_test_partition frees.elements
    (LayerRefinedProductionCohortSource plan .unplaced) (fun source => selected.val (.inr source))
  have kept : (fun source => ¬ selected.val (.inr source) ∧
      LayerRefinedProductionCohortSource plan .unplaced source) =
      LayerRefinedProductionCohortSource (layerSelectionSuccessor plan selected) .unplaced := by
    funext source
    apply propext
    unfold LayerRefinedProductionCohortSource
    rw [layer_placement_cohort_unplaced, layer_placement_cohort_unplaced]
    change (¬ selected.val (.inr source) ∧ (plan.ret ≠ some source ∧ plan.position (.inr source) = 0)) ↔
      plan.ret ≠ some source ∧ layerPlacementNextPosition plan.position plan.depth selected.val (.inr source) = 0
    rw [layer_placement_next_unplaced]
    exact ⟨fun hit => ⟨hit.2.1, hit.2.2, hit.1⟩, fun hit => ⟨hit.2.2, hit.1, hit.2.1⟩⟩
  have picked : (fun source => selected.val (.inr source) ∧
      LayerRefinedProductionCohortSource plan .unplaced source) =
      (fun source => selected.val (.inr source) ∧ plan.ret ≠ some source) := by
    funext source
    apply propext
    exact ⟨fun hit => ⟨hit.1, hit.2.1⟩, fun hit => ⟨hit.1, hit.2,
      (layer_placement_cohort_unplaced plan (.inr source)).mpr
        (selected.property.1 (.inr source) hit.1)⟩⟩
  rw [kept, picked] at split
  omega

theorem layer_refined_production_selection_return_status (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) :
    layerRefinedProductionLiteralReturnStatus (layerSelectionSuccessor plan selected) =
      if layerSelectionReturnBit plan selected.val then 2 else layerRefinedProductionLiteralReturnStatus plan := by
  cases named : plan.ret with
  | none =>
    have noReturn : layerSelectionReturnBit plan selected.val = false := by
      simp [layerSelectionReturnBit, named]
    simp [layerRefinedProductionLiteralReturnStatus, layerSelectionSuccessor, layerPrefixNextPlan,
      named, noReturn]
  | some source =>
    by_cases chosen : selected.val (.inr source)
    · have yes := (layer_selection_return_bit_at plan selected.val source named).mpr chosen
      simp [layerRefinedProductionLiteralReturnStatus, layerSelectionSuccessor, layerPrefixNextPlan,
        layerPlacementNextPosition, named, chosen, yes]
    · have no : layerSelectionReturnBit plan selected.val = false := by
        cases shape : layerSelectionReturnBit plan selected.val with
        | false => rfl
        | true => exact False.elim (chosen ((layer_selection_return_bit_at plan selected.val source named).mp shape))
      simp [layerRefinedProductionLiteralReturnStatus, layerSelectionSuccessor, layerPrefixNextPlan,
        layerPlacementNextPosition, named, chosen, no]

theorem layer_refined_production_selection_previous_cones (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (cone : C) :
    decide (layerPlacementCohort (layerSelectionSuccessor plan selected) (.inl cone) = .previous) =
      decide (selected.val (.inl cone)) := by
  change decide (layerPlacementCohort
    (layerPrefixNextPlan plan selected.val selected.property.1 selected.property.2.1) (.inl cone) = .previous) = _
  rw [layer_placement_cohort_next]
  by_cases chosen : selected.val (.inl cone)
  · simp [chosen]
  · cases layerPlacementCohort plan (.inl cone) <;> simp [chosen]

theorem layer_refined_production_selection_older_cones (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (cone : C) :
    decide (layerPlacementCohort (layerSelectionSuccessor plan selected) (.inl cone) = .older) =
      (decide (layerPlacementCohort plan (.inl cone) = .previous) ||
        decide (layerPlacementCohort plan (.inl cone) = .older)) := by
  change decide (layerPlacementCohort
    (layerPrefixNextPlan plan selected.val selected.property.1 selected.property.2.1) (.inl cone) = .older) = _
  rw [layer_placement_cohort_next]
  by_cases chosen : selected.val (.inl cone)
  · have unplaced := (layer_placement_cohort_unplaced plan (.inl cone)).mpr
      (selected.property.1 (.inl cone) chosen)
    simp [chosen, unplaced]
  · cases layerPlacementCohort plan (.inl cone) <;> simp [chosen]

/-- All six literal cache fields follow the numerical update. The
remaining coefficient-layer obligation is to derive the distribution
of the explicit older class dictionary used here. -/
theorem layer_refined_production_selection_cache_fields (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (before after : LayerTrackedValues F)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan before cache)
    (selected : LayerNextSelection plan) (cap : Nat) :
    layerRefinedProductionCacheOfPrefix frees (layerSelectionSuccessor plan selected) after cap =
      layerRefinedProductionCacheNext cache (fun cone => decide (selected.val (.inl cone)))
        (selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret ≠ some source))
        (layerRefinedProductionCacheOfPrefix frees (layerSelectionSuccessor plan selected) after cap).olderPhysical
        (layerSelectionReturnBit plan selected.val) := by
  apply layer_refined_production_cache_data_ext
  · funext cone
    exact layer_refined_production_selection_previous_cones plan selected cone
  · funext cone
    change decide (layerPlacementCohort (layerSelectionSuccessor plan selected) (.inl cone) = .older) =
      (cache.previousCones cone || cache.olderCones cone)
    rw [rep.previousCones, rep.olderCones]
    exact layer_refined_production_selection_older_cones plan selected cone
  · exact layer_refined_production_selection_previous_count frees plan selected
  · rfl
  · change (layerRefinedProductionCohortSourceListing frees (layerSelectionSuccessor plan selected)
        .unplaced).elements.length = cache.unplacedPhysical - _
    rw [rep.unplacedPhysical]
    exact layer_refined_production_selection_unplaced_count frees plan selected
  · change layerRefinedProductionLiteralReturnStatus (layerSelectionSuccessor plan selected) =
      if layerSelectionReturnBit plan selected.val then 2 else cache.returnStatus
    rw [rep.returnStatus]
    exact layer_refined_production_selection_return_status plan selected

end ReducibleFlow.Formal

