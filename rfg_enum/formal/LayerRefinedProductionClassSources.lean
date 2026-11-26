module
public import LayerRefinedProductionCacheKey
public import ColoredLabelIsomorphisms

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {F : Type u}

open Classical

/-- Disjoint physical labels for a class list. Repeated tags remain
disjoint source groups and zero masses contribute no labels. -/
abbrev LayerRefinedProductionClassSource : LayerRefinedProductionClasses → Type
  | [] => Empty
  | head :: tail => Sum (Fin head.snd) (LayerRefinedProductionClassSource tail)

def layerRefinedProductionClassSourceListing :
    (classes : LayerRefinedProductionClasses) → FiniteListing (LayerRefinedProductionClassSource classes)
  | [] => { elements := [], nodup := List.nodup_nil, complete := fun source => nomatch source }
  | head :: tail => sumListing (finListing head.snd) (layerRefinedProductionClassSourceListing tail)

def layerRefinedProductionClassSourceTag :
    (classes : LayerRefinedProductionClasses) → LayerRefinedProductionClassSource classes → Nat × Bool
  | [], source => nomatch source
  | head :: _, .inl _ => head.fst
  | _ :: tail, .inr source => layerRefinedProductionClassSourceTag tail source

theorem layer_refined_production_class_source_count (classes : LayerRefinedProductionClasses) :
    (layerRefinedProductionClassSourceListing classes).elements.length =
      layerRefinedProductionClassTotal classes := by
  induction classes with
  | nil => rfl
  | cons head tail ih =>
    simp only [layerRefinedProductionClassSourceListing, sumListing, List.length_append,
      List.length_map, fin_listing_length, ih, layerRefinedProductionClassTotal,
      List.map_cons, List.sum_cons]

theorem selection_size_constant_test (frees : FiniteListing F) (test : Prop) :
    selectionSize frees.elements (fun _ => test) = if test then frees.elements.length else 0 := by
  by_cases hit : test
  · simp only [selectionSize, hit, decide_true, if_true]
    exact congrArg List.length (List.filter_eq_self.mpr (fun _ _ => rfl))
  · simp only [selectionSize, hit, decide_false, if_false]
    have empty : frees.elements.filter (fun _ => false) = [] :=
      List.filter_eq_nil_iff.mpr (fun _ _ => by simp)
    rw [empty]
    rfl

/-- The source word's actual tag fibers have the entire supplied
class histogram, including repeated and zero-count entries. -/
theorem layer_refined_production_class_source_histogram
    (classes : LayerRefinedProductionClasses) (output : Nat × Bool) :
    selectionSize (layerRefinedProductionClassSourceListing classes).elements
      (fun source => layerRefinedProductionClassSourceTag classes source = output) =
      layerRefinedProductionClassHistogram classes output := by
  induction classes with
  | nil => rfl
  | cons head tail ih =>
    have tests : (fun source : LayerRefinedProductionClassSource (head :: tail) =>
        layerRefinedProductionClassSourceTag (head :: tail) source = output) =
        Sum.elim (fun _ => head.fst = output)
          (fun source => layerRefinedProductionClassSourceTag tail source = output) := by
      funext source
      cases source <;> rfl
    rw [layerRefinedProductionClassSourceListing, tests]
    rw [selection_size_marked_sum, selection_size_constant_test, fin_listing_length, ih]
    simp only [layerRefinedProductionClassHistogram, List.map_cons, List.sum_cons]
    by_cases same : head.fst = output <;> simp only [same, if_true, if_false]

theorem layer_refined_production_class_source_fiber_count
    (classes : LayerRefinedProductionClasses) (output : Nat × Bool) :
    (tagFiberListing (layerRefinedProductionClassSourceListing classes)
      (layerRefinedProductionClassSourceTag classes) output).elements.length =
      layerRefinedProductionClassHistogram classes output := by
  have count := selection_size_listing (layerRefinedProductionClassSourceListing classes)
    (fun source => layerRefinedProductionClassSourceTag classes source = output)
  exact count.trans (layer_refined_production_class_source_histogram classes output)

/-- An exact data-representation relation: every actual source is
counted by its whole degree/return-shot tag, not by a partial signature. -/
def LayerRefinedProductionSourceCounts (frees : FiniteListing F) (tag : F → Nat × Bool)
    (classes : LayerRefinedProductionClasses) : Prop :=
  ∀ output, selectionSize frees.elements (fun source => tag source = output) =
    layerRefinedProductionClassHistogram classes output

/-- Constructed finite fiber reindexing. This chooses only label order,
not a future state, count, graph or representative's multiplicity. -/
noncomputable def layerRefinedProductionSourceLabels (frees : FiniteListing F)
    (tag : F → Nat × Bool) (classes : LayerRefinedProductionClasses)
    (counts : LayerRefinedProductionSourceCounts frees tag classes) :
    ColoredLabelIso tag (layerRefinedProductionClassSourceTag classes) :=
  equalColorSizeLabels frees (layerRefinedProductionClassSourceListing classes)
    tag (layerRefinedProductionClassSourceTag classes) (fun output =>
      (selection_size_listing frees (fun source => tag source = output)).trans
        ((counts output).trans (layer_refined_production_class_source_fiber_count classes output).symm))

theorem layer_refined_production_source_labels_tag (frees : FiniteListing F)
    (tag : F → Nat × Bool) (classes : LayerRefinedProductionClasses)
    (counts : LayerRefinedProductionSourceCounts frees tag classes) (source : F) :
    layerRefinedProductionClassSourceTag classes
      ((layerRefinedProductionSourceLabels frees tag classes counts).val.forward source) = tag source :=
  (layerRefinedProductionSourceLabels frees tag classes counts).property source

end ReducibleFlow.Formal

