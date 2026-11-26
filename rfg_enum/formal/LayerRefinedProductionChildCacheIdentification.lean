module
public import LayerRefinedProductionChildPrefixRepresentation
public import LayerRefinedProductionEscapeLookup

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

theorem layer_refined_production_source_bound_of_counts (frees : FiniteListing F)
    (tag : F → Nat × Bool) (classes : LayerRefinedProductionClasses)
    (counts : LayerRefinedProductionSourceCounts frees tag classes) (cap : Nat)
    (bounded : LayerRefinedProductionClassesBounded classes cap) (source : F) :
    (tag source).fst ≤ cap := by
  have positive := (selection_size_positive_iff_exists frees (fun entry => tag entry = tag source)).mpr
    ⟨source, rfl⟩
  rw [counts (tag source)] at positive
  obtain ⟨entry, member, same, _⟩ :=
    (layer_refined_production_histogram_positive_iff classes (tag source)).mp positive
  rw [← congrArg Prod.fst same]
  exact bounded entry member

/-- Whole-tag count equality determines the canonical dictionary
without selecting a source arrangement or a representative future. -/
theorem layer_refined_production_source_classes_of_counts (frees : FiniteListing F)
    (tag : F → Nat × Bool) (classes : LayerRefinedProductionClasses)
    (counts : LayerRefinedProductionSourceCounts frees tag classes) (cap : Nat) :
    layerRefinedProductionSourceClasses frees tag cap =
      layerRefinedProductionCanonicalClasses cap classes := by
  unfold layerRefinedProductionSourceClasses
  apply layer_refined_production_canonical_equal_at_same_bound
  funext output
  exact (layer_refined_production_source_entries_counts frees tag output).symm.trans (counts output)

theorem layer_refined_production_child_cache_identification (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (before after : LayerTrackedValues F) (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan before cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn)
    (classes : LayerRefinedProductionClasses) (cap : Nat)
    (counts : LayerRefinedProductionSourceCounts
      (layerRefinedProductionCohortSourceListing frees (layerSelectionSuccessor plan selected) .older)
      (fun source => layerRefinedProductionTrackedSourceTag after source.val) classes)
    (fixed : layerRefinedProductionCanonicalClasses cap classes = classes) :
    layerRefinedProductionCacheOfPrefix frees (layerSelectionSuccessor plan selected) after cap =
      layerRefinedProductionCacheNext cache chosen fresh classes pickedReturn := by
  have components := layer_refined_production_selection_key_components frees plan selected chosen fresh pickedReturn keyMatch
  have classesEqual :
      (layerRefinedProductionCacheOfPrefix frees (layerSelectionSuccessor plan selected) after cap).olderPhysical = classes :=
    (layer_refined_production_source_classes_of_counts _ _ classes counts cap).trans fixed
  have actual := layer_refined_production_selection_cache_fields frees plan before after cache rep selected cap
  rw [components.1, components.2.1, components.2.2, classesEqual] at actual
  exact actual

theorem layer_refined_production_raw_child_cache_identification (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn)
    (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes)
    (classes : LayerRefinedProductionClasses) (cap : Nat)
    (histogramMatch : (layerRefinedProductionRawSourceEmissionObservation cones frees plan selected regimes enabled value rows).fst =
      layerRefinedProductionClassHistogram classes)
    (fixed : layerRefinedProductionCanonicalClasses cap classes = classes) :
    layerRefinedProductionCacheOfPrefix frees (layerSelectionSuccessor plan selected)
      (layerRawTrackedNext cones frees plan selected
        (layerCurrentRowsConfiguration plan selected regimes enabled rows) value) cap =
      layerRefinedProductionCacheNext cache chosen fresh classes pickedReturn :=
  layer_refined_production_child_cache_identification frees plan selected value _ cache rep chosen fresh pickedReturn
    keyMatch classes cap (fun output => congrFun histogramMatch output) fixed

end ReducibleFlow.Formal


