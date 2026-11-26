module
public import LayerRefinedProductionRelevantSourceCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- The one virtual source is present precisely at either legal nonzero
return status. No graph, state representative or future value is chosen. -/
def layerRefinedCanonicalVirtualCount (cache : LayerRefinedProductionCacheData C) : Nat :=
  if cache.returnStatus = 1 ∨ cache.returnStatus = 2 then 1 else 0

abbrev LayerRefinedCanonicalSource (cache : LayerRefinedProductionCacheData C) : Type :=
  Sum (Fin cache.previousPhysical)
    (Sum (LayerRefinedProductionClassSource cache.olderPhysical)
      (Sum (Fin cache.unplacedPhysical) (Fin (layerRefinedCanonicalVirtualCount cache))))

def layerRefinedCanonicalSourceListing (cache : LayerRefinedProductionCacheData C) :
    FiniteListing (LayerRefinedCanonicalSource cache) :=
  sumListing (finListing cache.previousPhysical)
    (sumListing (layerRefinedProductionClassSourceListing cache.olderPhysical)
      (sumListing (finListing cache.unplacedPhysical)
        (finListing (layerRefinedCanonicalVirtualCount cache))))

def layerRefinedCanonicalVirtualTag (cache : LayerRefinedProductionCacheData C) :
    LayerRefinedProductionRelevantTag :=
  ((if cache.returnStatus = 1 then .unplaced else .older, true), (0, false))

def layerRefinedCanonicalSourceTag (cache : LayerRefinedProductionCacheData C) :
    LayerRefinedCanonicalSource cache → LayerRefinedProductionRelevantTag
  | .inl _ => ((.previous, false), (0, false))
  | .inr (.inl source) => ((.older, false), layerRefinedProductionClassSourceTag cache.olderPhysical source)
  | .inr (.inr (.inl _)) => ((.unplaced, false), (0, false))
  | .inr (.inr (.inr _)) => layerRefinedCanonicalVirtualTag cache

theorem layer_refined_canonical_source_word_length (cache : LayerRefinedProductionCacheData C) :
    (layerRefinedCanonicalSourceListing cache).elements.length =
      cache.previousPhysical + (layerRefinedProductionClassTotal cache.olderPhysical +
        (cache.unplacedPhysical + layerRefinedCanonicalVirtualCount cache)) := by
  simp only [layerRefinedCanonicalSourceListing, sumListing, List.length_append,
    List.length_map, fin_listing_length, layer_refined_production_class_source_count]

theorem layer_refined_canonical_old_source_histogram (cache : LayerRefinedProductionCacheData C)
    (output : LayerRefinedProductionRelevantTag) :
    selectionSize (layerRefinedProductionClassSourceListing cache.olderPhysical).elements
      (fun source => ((LayerPlacementCohort.older, false),
        layerRefinedProductionClassSourceTag cache.olderPhysical source) = output) =
      if output.fst = (.older, false) then
        layerRefinedProductionClassHistogram cache.olderPhysical output.snd else 0 := by
  classical
  rcases output with ⟨front, back⟩
  by_cases same : front = (.older, false)
  · subst front
    have tests : (fun source : LayerRefinedProductionClassSource cache.olderPhysical =>
        ((LayerPlacementCohort.older, false), layerRefinedProductionClassSourceTag cache.olderPhysical source) =
          ((.older, false), back)) =
        (fun source => layerRefinedProductionClassSourceTag cache.olderPhysical source = back) := by
      funext source
      apply propext
      simp only [Prod.mk.injEq, true_and]
    rw [tests, layer_refined_production_class_source_histogram]
    simp
  · have tests : (fun source : LayerRefinedProductionClassSource cache.olderPhysical =>
        ((LayerPlacementCohort.older, false), layerRefinedProductionClassSourceTag cache.olderPhysical source) =
          (front, back)) = (fun _ => False) := by
      funext source
      apply propext
      simp [Prod.mk.injEq, Ne.symm same]
    rw [tests, selection_size_constant_test]
    simp [same]

theorem layer_refined_canonical_source_histogram_split (cache : LayerRefinedProductionCacheData C)
    (output : LayerRefinedProductionRelevantTag) :
    selectionSize (layerRefinedCanonicalSourceListing cache).elements
      (fun source => layerRefinedCanonicalSourceTag cache source = output) =
      (if ((LayerPlacementCohort.previous, false), (0, false)) = output then cache.previousPhysical else 0) +
      ((if output.fst = (.older, false) then layerRefinedProductionClassHistogram cache.olderPhysical output.snd else 0) +
      ((if ((LayerPlacementCohort.unplaced, false), (0, false)) = output then cache.unplacedPhysical else 0) +
       (if layerRefinedCanonicalVirtualTag cache = output then layerRefinedCanonicalVirtualCount cache else 0))) := by
  classical
  have tests : (fun source : LayerRefinedCanonicalSource cache => layerRefinedCanonicalSourceTag cache source = output) =
      Sum.elim (fun _ => ((LayerPlacementCohort.previous, false), (0, false)) = output)
        (Sum.elim (fun source => ((LayerPlacementCohort.older, false),
            layerRefinedProductionClassSourceTag cache.olderPhysical source) = output)
          (Sum.elim (fun _ => ((LayerPlacementCohort.unplaced, false), (0, false)) = output)
            (fun _ => layerRefinedCanonicalVirtualTag cache = output))) := by
    funext source
    cases source with
    | inl source => rfl
    | inr source =>
      cases source with
      | inl source => rfl
      | inr source => cases source <;> rfl
  rw [tests, layerRefinedCanonicalSourceListing]
  rw [selection_size_marked_sum, selection_size_marked_sum, selection_size_marked_sum]
  simp only [selection_size_constant_test, fin_listing_length]
  rw [layer_refined_canonical_old_source_histogram]

/-- All reduced whole-counter fibers are reconstructed uniformly, not
merely their totals or degree-positive projections. -/
theorem layer_refined_canonical_source_word_population (cache : LayerRefinedProductionCacheData C)
    (output : LayerRefinedProductionRelevantTag) :
    selectionSize (layerRefinedCanonicalSourceListing cache).elements
      (fun source => layerRefinedCanonicalSourceTag cache source = output) =
      layerRefinedProductionCacheRelevantPopulation cache output := by
  rw [layer_refined_canonical_source_histogram_split]
  rcases output with ⟨⟨cohort, marked⟩, tag⟩
  by_cases zero : tag = (0, false)
  · subst tag
    cases cohort <;> cases marked <;>
      by_cases pending : cache.returnStatus = 1 <;>
      by_cases placed : cache.returnStatus = 2 <;>
      simp_all [layerRefinedCanonicalVirtualTag, layerRefinedCanonicalVirtualCount,
        layerRefinedProductionCacheRelevantPopulation]
  · cases cohort <;> cases marked <;>
      by_cases pending : cache.returnStatus = 1 <;>
      simp [layerRefinedCanonicalVirtualTag, layerRefinedCanonicalVirtualCount,
        layerRefinedProductionCacheRelevantPopulation, pending, zero, Ne.symm zero]

theorem layer_refined_canonical_source_word_fiber (cache : LayerRefinedProductionCacheData C)
    (output : LayerRefinedProductionRelevantTag) :
    (tagFiberListing (layerRefinedCanonicalSourceListing cache)
      (layerRefinedCanonicalSourceTag cache) output).elements.length =
      layerRefinedProductionCacheRelevantPopulation cache output :=
  (selection_size_listing (layerRefinedCanonicalSourceListing cache)
    (fun source => layerRefinedCanonicalSourceTag cache source = output)).trans
      (layer_refined_canonical_source_word_population cache output)

end ReducibleFlow.Formal

