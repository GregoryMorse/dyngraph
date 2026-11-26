module
public import LayerRefinedProductionLiteralPacketGuards
public import LayerRefinedProductionCacheValidity

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

def layerRefinedProductionNormalizeOlderCache (cache : LayerRefinedProductionCacheData C)
    (cap : Nat) : LayerRefinedProductionCacheData C :=
  { cache with olderPhysical := layerRefinedProductionCanonicalClasses cap cache.olderPhysical }

theorem layer_refined_production_prefix_normalize_older (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache) (cap : Nat)
    (bounded : LayerRefinedProductionClassesBounded cache.olderPhysical cap) :
    LayerRefinedProductionPrefixRep frees plan value
      (layerRefinedProductionNormalizeOlderCache cache cap) where
  previousCones := rep.previousCones
  olderCones := rep.olderCones
  previousPhysical := rep.previousPhysical
  previousZero := rep.previousZero
  olderPhysical := layer_refined_production_source_counts_canonical _ _ _ rep.olderPhysical cap bounded
  unplacedPhysical := rep.unplacedPhysical
  returnStatus := rep.returnStatus

theorem layer_refined_production_cache_remaining_ignores_older (cones : FiniteListing C)
    (cache : LayerRefinedProductionCacheData C) (chosen : C → Bool) (fresh : Nat)
    (first second : LayerRefinedProductionClasses) (pickedReturn : Bool) :
    layerRefinedProductionCacheRemaining cones
      (layerRefinedProductionCacheNext cache chosen fresh first pickedReturn) =
    layerRefinedProductionCacheRemaining cones
      (layerRefinedProductionCacheNext cache chosen fresh second pickedReturn) := rfl

/-- The degree domain is fixed by the child placement budget, not by
the smaller, branch-specific parent-plus-target cutoff. -/
def layerRefinedProductionFixedChildCap (cones : FiniteListing C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C) (chosen : C → Bool) (fresh : Nat)
    (pickedReturn : Bool) : Nat :=
  ownerWidth - layerRefinedProductionCacheRemaining cones
    (layerRefinedProductionCacheNext cache chosen fresh [] pickedReturn)

theorem layer_refined_production_class_emission_fixed_child_bound (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn)
    (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool)
    (previousBound : previousTargets ≤ layerPlainProductionSelectedSize cones chosen fresh pickedReturn)
    (olderBound : olderTargets ≤ layerPlainProductionSelectedSize cones chosen fresh pickedReturn)
    (previousEligible : previousReturn = true → pickedReturn = true)
    (olderEligible : olderReturn = true → pickedReturn = true)
    (entry : LayerRefinedProductionClassKey × Int)
    (member : entry ∈ layerRefinedProductionCacheClassTable cones ownerWidth cache
      previousTargets olderTargets previousReturn olderReturn) :
    LayerRefinedProductionClassesBounded entry.fst.fst
      (layerRefinedProductionFixedChildCap cones ownerWidth cache chosen fresh pickedReturn) := by
  have child := layer_refined_production_cache_class_next_valid cones focus ownerWidth cache valid
    chosen fresh pickedReturn legal previousTargets olderTargets previousReturn olderReturn
    previousBound olderBound previousEligible olderEligible entry member
  exact child.degreeBound

def layerRefinedProductionFixedChildClassTable (cones : FiniteListing C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C) (chosen : C → Bool) (fresh : Nat)
    (pickedReturn : Bool) (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool) :
    FiniteWeightedTable LayerRefinedProductionClassKey :=
  weightedTableCompact (weightedTablePushforward
    (layerRefinedProductionCanonicalClassKey
      (layerRefinedProductionFixedChildCap cones ownerWidth cache chosen fresh pickedReturn))
    (layerRefinedProductionCacheClassTable cones ownerWidth cache
      previousTargets olderTargets previousReturn olderReturn))

/-- Normalization at the uniform child cap is lossless for every joint
histogram/shot observation. Coalescing therefore cannot erase a branch
merely because its earlier local cutoff was smaller. -/
theorem layer_refined_production_fixed_child_class_observation (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn)
    (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool)
    (previousBound : previousTargets ≤ layerPlainProductionSelectedSize cones chosen fresh pickedReturn)
    (olderBound : olderTargets ≤ layerPlainProductionSelectedSize cones chosen fresh pickedReturn)
    (previousEligible : previousReturn = true → pickedReturn = true)
    (olderEligible : olderReturn = true → pickedReturn = true)
    (observe : LayerRefinedPopulationObservation → Int) :
    weightedTableObservation
      (layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
        previousTargets olderTargets previousReturn olderReturn)
      (fun key => observe (layerRefinedProductionInterpretClassKey key)) =
    weightedTableObservation
      (layerRefinedProductionCacheClassTable cones ownerWidth cache
        previousTargets olderTargets previousReturn olderReturn)
      (fun key => observe (layerRefinedProductionInterpretClassKey key)) := by
  rw [layerRefinedProductionFixedChildClassTable, weighted_table_compact_observation,
    weighted_table_pushforward_observation]
  unfold weightedTableObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry member
  have bounded := layer_refined_production_class_emission_fixed_child_bound cones focus ownerWidth
    cache valid chosen fresh pickedReturn legal previousTargets olderTargets previousReturn olderReturn
    previousBound olderBound previousEligible olderEligible entry member
  exact congrArg (fun key => entry.snd * observe key)
    (layer_refined_production_canonical_key_interpretation _ entry.fst bounded)

end ReducibleFlow.Formal


