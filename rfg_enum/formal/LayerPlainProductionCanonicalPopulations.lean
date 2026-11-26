module
public import LayerPlainProductionCanonicalCones

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- Fully arithmetic free populations. A placed virtual return is put
in the previous cohort: this preserves newest-layer occupancy even
when the return alone was the latest selected node. Its historical
previous/older distinction is already proved irrelevant to futures. -/
def layerPlainProductionCanonicalPopulation (cache : LayerPlainProductionCacheData C)
    (tag : LayerPlainMergedSourceTag) : Nat :=
  if tag.fst.snd then
    if tag.snd then 0 else
      match tag.fst.fst with
      | .unplaced => if cache.returnStatus = 1 then 1 else 0
      | .previous => if cache.returnStatus = 2 then 1 else 0
      | .older => 0
  else
    match tag.fst.fst with
    | .unplaced => if tag.snd then 0 else cache.unplacedPhysical
    | .previous => if tag.snd then 0 else cache.previousPhysical
    | .older => cache.olderPhysical tag.snd

theorem layer_plain_cache_canonical_population_guard (cache : LayerPlainProductionCacheData C) :
    LayerNumericPlainPopulationGuard (layerPlainProductionCanonicalPopulation cache) := by
  intro tag positive idle
  rcases tag with ⟨⟨cohort, marked⟩, bit⟩
  cases cohort <;> cases marked <;> cases bit <;>
    simp_all [layerPlainProductionCanonicalPopulation]

def layerPlainProductionCanonicalVirtualCount (cache : LayerPlainProductionCacheData C) : Nat :=
  numericPopulationMarkedCount layerPlainMergedSourceTagListing
    (layerPlainProductionCanonicalPopulation cache) (fun tag => tag.fst.snd)

theorem layer_plain_cache_canonical_virtual_count (cache : LayerPlainProductionCacheData C) :
    layerPlainProductionCanonicalVirtualCount cache =
      (if cache.returnStatus = 1 then 1 else 0) + (if cache.returnStatus = 2 then 1 else 0) := by
  simp [layerPlainProductionCanonicalVirtualCount, numericPopulationMarkedCount,
    layerPlainMergedSourceTagListing, layerPlainProductionCanonicalPopulation,
    productListing, listProduct, boolListing, layerPlacementCohortListing]

theorem layer_plain_cache_canonical_return_bound (cache : LayerPlainProductionCacheData C) :
    layerPlainProductionCanonicalVirtualCount cache ≤ 1 := by
  rw [layer_plain_cache_canonical_virtual_count]
  by_cases pending : cache.returnStatus = 1 <;> by_cases placed : cache.returnStatus = 2 <;>
    simp_all

theorem layer_plain_cache_initial_placed_population_zero (cache : LayerPlainProductionCacheData C)
    (first : LayerPlainProductionCacheFirst cache) (tag : LayerPlainMergedSourceTag)
    (placed : tag.fst.fst ≠ .unplaced) :
    layerPlainProductionCanonicalPopulation cache tag = 0 := by
  rcases first with ⟨_, previousZero, olderZero, olderOne, returnNotPlaced⟩
  rcases tag with ⟨⟨cohort, marked⟩, bit⟩
  cases cohort with
  | unplaced => exact False.elim (placed rfl)
  | previous =>
    cases marked <;> cases bit <;>
      simp [layerPlainProductionCanonicalPopulation, previousZero, returnNotPlaced]
  | older =>
    cases marked <;> cases bit <;>
      simp [layerPlainProductionCanonicalPopulation, olderZero, olderOne]

/-- The initial phase forbids every placed population. In the other
phase, the fixed depth n_cones+2 supports both physical cohorts. -/
theorem layer_plain_cache_canonical_population_support (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) (tag : LayerPlainMergedSourceTag)
    (positive : 0 < layerPlainProductionCanonicalPopulation cache tag) :
    LayerPlainCohortDepthSupport (layerPlainProductionCanonicalDepth cones cache) tag.fst.fst := by
  by_cases first : layerPlainProductionCacheFirstCheck cones cache = true
  · by_cases unplaced : tag.fst.fst = .unplaced
    · simp [LayerPlainCohortDepthSupport, unplaced]
    · have zero := layer_plain_cache_initial_placed_population_zero cache
        ((layer_plain_cache_first_check_iff cones cache).mp first) tag unplaced
      rw [zero] at positive
      omega
  · rw [layerPlainProductionCanonicalDepth, if_neg first]
    cases tag.fst.fst <;> simp [LayerPlainCohortDepthSupport]

def layerPlainProductionCanonicalReturnStatus (cache : LayerPlainProductionCacheData C) : Nat :=
  if layerPlainProductionCanonicalVirtualCount cache = 0 then 0
  else if 0 < layerPlainProductionCanonicalPopulation cache ((.unplaced, true), false) then 1 else 2

theorem layer_plain_cache_canonical_return_status (cache : LayerPlainProductionCacheData C)
    (bounded : cache.returnStatus ≤ 2) :
    layerPlainProductionCanonicalReturnStatus cache = cache.returnStatus := by
  have statuses : cache.returnStatus = 0 ∨ cache.returnStatus = 1 ∨ cache.returnStatus = 2 := by omega
  rcases statuses with status | status | status <;>
    simp [layerPlainProductionCanonicalReturnStatus, layer_plain_cache_canonical_virtual_count,
      layerPlainProductionCanonicalPopulation, status]

end ReducibleFlow.Formal

