module
public import LayerRefinedProductionRawChildInvariants

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

theorem layer_refined_production_selection_key_components (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn) :
    (fun cone => decide (selected.val (.inl cone))) = chosen ∧
      selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret ≠ some source) = fresh ∧
        layerSelectionReturnBit plan selected.val = pickedReturn := by
  have coneKey := congrArg (fun key => key.fst.fst) keyMatch
  have returnKey := congrArg (fun key => key.fst.snd) keyMatch
  have freshKey := congrArg Prod.snd keyMatch
  constructor
  · funext cone
    have point := congrFun coneKey cone
    change selected.val (.inl cone) = (chosen cone = true) at point
    rw [point]
    simp
  · constructor
    · exact (layer_regime_fresh_listing_count frees plan selected).symm.trans
        ((layer_fresh_selected_count_regime frees plan selected).symm.trans freshKey)
    · exact returnKey

/-- The complete child representation follows from the literal
selection key and the whole emitted histogram. No degree-cap choice,
reference future, or hidden labelability premise is required. -/
theorem layer_refined_production_child_prefix_rep (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (before after : LayerTrackedValues F) (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan before cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn)
    (classes : LayerRefinedProductionClasses)
    (previousZero : LayerRefinedProductionPreviousZero (layerSelectionSuccessor plan selected) after)
    (olderCounts : LayerRefinedProductionSourceCounts
      (layerRefinedProductionCohortSourceListing frees (layerSelectionSuccessor plan selected) .older)
      (fun source => layerRefinedProductionTrackedSourceTag after source.val) classes) :
    LayerRefinedProductionPrefixRep frees (layerSelectionSuccessor plan selected) after
      (layerRefinedProductionCacheNext cache chosen fresh classes pickedReturn) := by
  have components := layer_refined_production_selection_key_components frees plan selected chosen fresh pickedReturn keyMatch
  constructor
  · intro cone
    exact (congrFun components.1 cone).symm.trans
      (layer_refined_production_selection_previous_cones plan selected cone).symm
  · intro cone
    change (cache.previousCones cone || cache.olderCones cone) = _
    rw [rep.previousCones, rep.olderCones]
    exact (layer_refined_production_selection_older_cones plan selected cone).symm
  · exact components.2.1.symm.trans
      (layer_refined_production_selection_previous_count frees plan selected).symm
  · exact previousZero
  · exact olderCounts
  · change cache.unplacedPhysical - fresh = _
    rw [rep.unplacedPhysical, ← components.2.1]
    exact (layer_refined_production_selection_unplaced_count frees plan selected).symm
  · change (if pickedReturn then 2 else cache.returnStatus) = _
    rw [← components.2.2, rep.returnStatus]
    exact (layer_refined_production_selection_return_status plan selected).symm

theorem layer_refined_production_literal_child_prefix_rep (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn)
    (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes)
    (classes : LayerRefinedProductionClasses)
    (histogramMatch : layerRefinedProductionSourceRowsOlderObservation cones frees plan selected regimes value rows =
      layerRefinedProductionClassHistogram classes) :
    LayerRefinedProductionPrefixRep frees (layerSelectionSuccessor plan selected)
      (layerRefinedProductionSourceRowsValues cones frees plan selected regimes value rows)
      (layerRefinedProductionCacheNext cache chosen fresh classes pickedReturn) :=
  layer_refined_production_child_prefix_rep frees plan selected value _ cache rep chosen fresh pickedReturn
    keyMatch classes
    (layer_refined_production_raw_child_previous_zero cones frees plan selected regimes value idle rows)
    (fun output => congrFun histogramMatch output)

theorem layer_refined_production_raw_child_prefix_rep (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn)
    (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes)
    (classes : LayerRefinedProductionClasses)
    (histogramMatch : (layerRefinedProductionRawSourceEmissionObservation cones frees plan selected regimes enabled value rows).fst =
      layerRefinedProductionClassHistogram classes) :
    LayerRefinedProductionPrefixRep frees (layerSelectionSuccessor plan selected)
      (layerRawTrackedNext cones frees plan selected
        (layerCurrentRowsConfiguration plan selected regimes enabled rows) value)
      (layerRefinedProductionCacheNext cache chosen fresh classes pickedReturn) := by
  rw [layer_current_degree_values_raw]
  apply layer_refined_production_literal_child_prefix_rep cones frees plan selected regimes value idle cache rep
    chosen fresh pickedReturn keyMatch rows classes
  change (fun output => selectionSize
    (layerRefinedProductionCohortSourceListing frees (layerSelectionSuccessor plan selected) .older).elements
    (fun source => layerRefinedProductionTrackedSourceTag
      (layerRawTrackedNext cones frees plan selected
        (layerCurrentRowsConfiguration plan selected regimes enabled rows) value) source.val = output)) =
      layerRefinedProductionClassHistogram classes at histogramMatch
  rw [layer_current_degree_values_raw] at histogramMatch
  exact histogramMatch

end ReducibleFlow.Formal


