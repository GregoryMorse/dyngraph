module
public import LayerRefinedProductionCohortSources

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

def LayerRefinedProductionPreviousZero (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) : Prop :=
  ∀ source, layerPlacementCohort plan (.inr source) = .previous →
    value.degree source = 0 ∧ value.returnShots source = 0

noncomputable def layerRefinedProductionLiteralReturnStatus (plan : LayerPrefixPlan C F) : Nat :=
  match plan.ret with
  | none => 0
  | some source => if plan.position (.inr source) = 0 then 1 else 2

/-- Complete relation to literal prefix data. Exact older degree/shot
fibers, the separate fresh previous population, unplaced physical
sources, cone cohorts and optional-return status are all recorded. -/
structure LayerRefinedProductionPrefixRep (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (cache : LayerRefinedProductionCacheData C) : Prop where
  previousCones : ∀ cone, cache.previousCones cone =
    decide (layerPlacementCohort plan (.inl cone) = .previous)
  olderCones : ∀ cone, cache.olderCones cone =
    decide (layerPlacementCohort plan (.inl cone) = .older)
  previousPhysical : cache.previousPhysical =
    (layerRefinedProductionCohortSourceListing frees plan .previous).elements.length
  previousZero : LayerRefinedProductionPreviousZero plan value
  olderPhysical : LayerRefinedProductionSourceCounts
    (layerRefinedProductionCohortSourceListing frees plan .older)
    (fun source => layerRefinedProductionTrackedSourceTag value source.val) cache.olderPhysical
  unplacedPhysical : cache.unplacedPhysical =
    (layerRefinedProductionCohortSourceListing frees plan .unplaced).elements.length
  returnStatus : cache.returnStatus = layerRefinedProductionLiteralReturnStatus plan

/-- Construct the representation directly from actual finite source
tags. The degree cutoff has to be proved, and no future is selected. -/
noncomputable def layerRefinedProductionCacheOfPrefix (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (cap : Nat) :
    LayerRefinedProductionCacheData C where
  previousCones cone := decide (layerPlacementCohort plan (.inl cone) = .previous)
  olderCones cone := decide (layerPlacementCohort plan (.inl cone) = .older)
  previousPhysical := (layerRefinedProductionCohortSourceListing frees plan .previous).elements.length
  olderPhysical := layerRefinedProductionSourceClasses
    (layerRefinedProductionCohortSourceListing frees plan .older)
    (fun source => layerRefinedProductionTrackedSourceTag value source.val) cap
  unplacedPhysical := (layerRefinedProductionCohortSourceListing frees plan .unplaced).elements.length
  returnStatus := layerRefinedProductionLiteralReturnStatus plan

theorem layer_refined_production_prefix_rep_construct (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (cap : Nat)
    (previousZero : LayerRefinedProductionPreviousZero plan value)
    (bounded : ∀ source, LayerRefinedProductionCohortSource plan .older source →
      value.degree source ≤ cap) :
    LayerRefinedProductionPrefixRep frees plan value
      (layerRefinedProductionCacheOfPrefix frees plan value cap) where
  previousCones _ := rfl
  olderCones _ := rfl
  previousPhysical := rfl
  previousZero := previousZero
  olderPhysical := layer_refined_production_source_classes_counts _ _ cap
    (fun source => bounded source.val source.property)
  unplacedPhysical := rfl
  returnStatus := rfl

theorem layer_refined_production_previous_tag_zero (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (zero : LayerRefinedProductionPreviousZero plan value)
    (source : F) (previous : layerPlacementCohort plan (.inr source) = .previous) :
    layerRefinedProductionTrackedSourceTag value source = (0, false) := by
  have counters := zero source previous
  simp [layerRefinedProductionTrackedSourceTag, counters.1, counters.2]

theorem layer_refined_production_prefix_previous_counts (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache) :
    LayerRefinedProductionSourceCounts
      (layerRefinedProductionCohortSourceListing frees plan .previous)
      (fun source => layerRefinedProductionTrackedSourceTag value source.val)
      (layerRefinedProductionPreviousClasses cache.previousPhysical) := by
  rw [rep.previousPhysical]
  exact layer_refined_production_constant_source_counts _ _
    (fun source => layer_refined_production_previous_tag_zero plan value rep.previousZero
      source.val source.property.2)

/-- This is the source-count premise consumed by numerical transitions.
Only already placed physical sources are represented before terminal
closure; unplaced sources do not get an invented class population. -/
theorem layer_refined_production_prefix_placed_counts (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache) :
    LayerRefinedProductionSourceCounts (layerRefinedProductionPlacedSourceListing frees plan)
      (fun source => layerRefinedProductionTrackedSourceTag value source.val)
      (layerRefinedProductionCacheClasses cache) :=
  layer_refined_production_placed_source_counts frees plan _ _ _
    (layer_refined_production_prefix_previous_counts frees plan value cache rep) rep.olderPhysical

theorem layer_refined_production_prefix_placed_total (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache) :
    (layerRefinedProductionPlacedSourceListing frees plan).elements.length =
      cache.previousPhysical + layerRefinedProductionClassTotal cache.olderPhysical := by
  have total := layer_refined_production_actual_source_total
    (layerRefinedProductionPlacedSourceListing frees plan) _ _
    (layer_refined_production_prefix_placed_counts frees plan value cache rep)
  exact total.trans (layer_refined_production_cache_classes_total cache)

theorem layer_refined_production_prefix_older_shape (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (cap : Nat) :
    LayerRefinedProductionClassesPositive (layerRefinedProductionCacheOfPrefix frees plan value cap).olderPhysical ∧
      LayerRefinedProductionClassesUnique (layerRefinedProductionCacheOfPrefix frees plan value cap).olderPhysical ∧
        LayerRefinedProductionClassesBounded
          (layerRefinedProductionCacheOfPrefix frees plan value cap).olderPhysical cap :=
  layer_refined_production_source_classes_shape _ _ cap

end ReducibleFlow.Formal


