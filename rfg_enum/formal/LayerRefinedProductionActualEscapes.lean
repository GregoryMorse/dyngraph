module
public import LayerRefinedProductionEscapeSourceLabels

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {F : Type u}

open Classical

/-- Exact source-count data supplies a whole-family identity for any
actual physical label type, without a representative graph or future. -/
theorem layer_refined_production_actual_escape_literal_sum (frees : FiniteListing F)
    (tag : F → Nat × Bool) (classes : LayerRefinedProductionClasses)
    (counts : LayerRefinedProductionSourceCounts frees tag classes)
    (observe : ((Nat × Bool) → Nat) → Int) :
    ((layerRefinedProductionTaggedEscapeListing frees tag).elements.map (fun escape =>
      observe (layerRefinedProductionTaggedEscapeHistogram frees tag escape))).sum =
    ((layerRefinedProductionEscapeAssignmentsListing classes).elements.map (fun choices =>
      observe (layerRefinedProductionEscapeAssignmentHistogram classes choices))).sum :=
  (layer_refined_production_tagged_escape_weighted_transport frees
    (layerRefinedProductionClassSourceListing classes) tag (layerRefinedProductionClassSourceTag classes)
    (layerRefinedProductionSourceLabels frees tag classes counts) observe).trans
      (layer_refined_production_escape_source_literal_sum classes observe)

theorem layer_refined_production_actual_escape_dictionary_sum (frees : FiniteListing F)
    (tag : F → Nat × Bool) (classes : LayerRefinedProductionClasses)
    (counts : LayerRefinedProductionSourceCounts frees tag classes) (cap : Nat)
    (bounded : LayerRefinedProductionClassesBounded classes cap)
    (observe : ((Nat × Bool) → Nat) → Int) :
    ((layerRefinedProductionTaggedEscapeListing frees tag).elements.map (fun escape =>
      observe (layerRefinedProductionTaggedEscapeHistogram frees tag escape))).sum =
    weightedTableObservation (layerRefinedProductionEscapeDictionary cap classes)
      (fun output => observe (layerRefinedProductionClassHistogram output)) :=
  (layer_refined_production_actual_escape_literal_sum frees tag classes counts observe).trans
    (layer_refined_production_escape_dictionary_literal_sum cap classes bounded observe)

theorem layer_refined_production_actual_source_total (frees : FiniteListing F)
    (tag : F → Nat × Bool) (classes : LayerRefinedProductionClasses)
    (counts : LayerRefinedProductionSourceCounts frees tag classes) :
    frees.elements.length = layerRefinedProductionClassTotal classes := by
  let labels := (layerRefinedProductionSourceLabels frees tag classes counts).val
  have same := bijection_listing_length frees (layerRefinedProductionClassSourceListing classes)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact same.trans (layer_refined_production_class_source_count classes)

noncomputable def layerRefinedProductionTrackedSourceTag (value : LayerTrackedValues F) (source : F) : Nat × Bool :=
  (value.degree source, decide (value.returnShots source ≠ 0))

def layerRefinedProductionTrackedEscapeLabels (value : LayerTrackedValues F) :
    LabelIso (LayerTrackedEscapeBits value)
      (LayerRefinedProductionTaggedEscape (layerRefinedProductionTrackedSourceTag value)) where
  forward escape := ⟨escape.val, escape.property⟩
  backward escape := ⟨escape.val, escape.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

theorem layer_refined_production_tracked_escape_key (value : LayerTrackedValues F)
    (escape : LayerTrackedEscapeBits value) (source : F) :
    layerRefinedProductionTaggedEscapeKey (layerRefinedProductionTrackedSourceTag value)
      ((layerRefinedProductionTrackedEscapeLabels value).forward escape) source =
        layerTrackedFreeKey value escape source := rfl

theorem layer_refined_production_tracked_escape_histogram (frees : FiniteListing F)
    (value : LayerTrackedValues F) (escape : LayerTrackedEscapeBits value) :
    layerRefinedProductionTaggedEscapeHistogram frees (layerRefinedProductionTrackedSourceTag value)
      ((layerRefinedProductionTrackedEscapeLabels value).forward escape) =
        layerTrackedRefinedHistogram frees value escape := rfl

theorem layer_refined_production_tracked_escape_literal_sum (frees : FiniteListing F)
    (value : LayerTrackedValues F) (classes : LayerRefinedProductionClasses)
    (counts : LayerRefinedProductionSourceCounts frees (layerRefinedProductionTrackedSourceTag value) classes)
    (observe : ((Nat × Bool) → Nat) → Int) :
    ((layerTrackedEscapeListing frees value).elements.map (fun escape =>
      observe (layerTrackedRefinedHistogram frees value escape))).sum =
    ((layerRefinedProductionEscapeAssignmentsListing classes).elements.map (fun choices =>
      observe (layerRefinedProductionEscapeAssignmentHistogram classes choices))).sum := by
  have relabeled := weighted_sum_relabel_integer (layerTrackedEscapeListing frees value)
    (layerRefinedProductionTaggedEscapeListing frees (layerRefinedProductionTrackedSourceTag value))
    (layerRefinedProductionTrackedEscapeLabels value)
    (fun escape => observe (layerTrackedRefinedHistogram frees value escape))
    (fun escape => observe (layerRefinedProductionTaggedEscapeHistogram frees
      (layerRefinedProductionTrackedSourceTag value) escape)) (fun escape => congrArg observe
      (layer_refined_production_tracked_escape_histogram frees value escape).symm)
  exact relabeled.trans (layer_refined_production_actual_escape_literal_sum frees
    (layerRefinedProductionTrackedSourceTag value) classes counts observe)

/-- The production dictionary is the terminal escape count for actual
tracked physical sources, at every full histogram-sensitive weight. -/
theorem layer_refined_production_tracked_escape_dictionary_sum (frees : FiniteListing F)
    (value : LayerTrackedValues F) (classes : LayerRefinedProductionClasses)
    (counts : LayerRefinedProductionSourceCounts frees (layerRefinedProductionTrackedSourceTag value) classes)
    (cap : Nat) (bounded : LayerRefinedProductionClassesBounded classes cap)
    (observe : ((Nat × Bool) → Nat) → Int) :
    ((layerTrackedEscapeListing frees value).elements.map (fun escape =>
      observe (layerTrackedRefinedHistogram frees value escape))).sum =
    weightedTableObservation (layerRefinedProductionEscapeDictionary cap classes)
      (fun output => observe (layerRefinedProductionClassHistogram output)) :=
  (layer_refined_production_tracked_escape_literal_sum frees value classes counts observe).trans
    (layer_refined_production_escape_dictionary_literal_sum cap classes bounded observe)

theorem layer_refined_production_tracked_escape_dictionary_lookup (frees : FiniteListing F)
    (value : LayerTrackedValues F) (classes : LayerRefinedProductionClasses)
    (counts : LayerRefinedProductionSourceCounts frees (layerRefinedProductionTrackedSourceTag value) classes)
    (cap : Nat) (bounded : LayerRefinedProductionClassesBounded classes cap)
    (query : LayerRefinedProductionClasses)
    (fixed : layerRefinedProductionCanonicalClasses (cap + 1) query = query) :
    weightedTableLookup (layerRefinedProductionEscapeDictionary cap classes) query =
    ((layerTrackedEscapeListing frees value).elements.map (fun escape =>
      if layerTrackedRefinedHistogram frees value escape = layerRefinedProductionClassHistogram query
        then (1 : Int) else 0)).sum :=
  (layer_refined_production_escape_lookup_literal_count cap classes bounded query fixed).trans
    (layer_refined_production_tracked_escape_literal_sum frees value classes counts
      (fun histogram => if histogram = layerRefinedProductionClassHistogram query then (1 : Int) else 0)).symm

end ReducibleFlow.Formal

