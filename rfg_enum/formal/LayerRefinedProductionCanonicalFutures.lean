module
public import LayerRefinedProductionCanonicalInvariants
public import LayerRefinedProductionCacheFutures

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

/-- An actual cache-represented prefix has the same entire keyed refined
future as the explicit count-word constructor. No future representative
or equality of totals is supplied as a premise. Direct counters are
normalized because they are not fields of the production cache. -/
theorem layer_refined_actual_canonical_cache_future [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (occupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan value))
    (returns : LayerReturnCounterInvariant plan value)
    (layers : Nat) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedTable cones frees layers plan (layerRelativeRefinedValue value) key histogram =
      layerFutureRefinedTable cones (layerRefinedCanonicalSourceListing cache) layers
        (layerRefinedCanonicalPlan cones plan.focus plan.acyclic cache valid.plain)
        (layerRelativeRefinedValue (layerRefinedCanonicalValues cache)) key histogram :=
  layer_refined_production_cache_refined_future cones frees (layerRefinedCanonicalSourceListing cache)
    plan (layerRefinedCanonicalPlan cones plan.focus plan.acyclic cache valid.plain)
    value (layerRefinedCanonicalValues cache) idle
    (layer_refined_canonical_idle cones plan.focus plan.acyclic cache valid.plain) cache rep
    (layer_refined_canonical_prefix_rep cones plan.focus plan.acyclic ownerWidth cache valid) occupied
    (layer_refined_canonical_occupied cones plan.focus plan.acyclic ownerWidth cache valid) returns
    (layer_refined_canonical_return_invariant cones plan.focus plan.acyclic ownerWidth cache valid)
    (fun _ => rfl) layers key histogram

theorem layer_refined_actual_canonical_complete_evaluation [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (occupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan value))
    (returns : LayerReturnCounterInvariant plan value)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedEvaluation cones frees plan (layerRelativeRefinedValue value) key histogram =
      layerFutureRefinedEvaluation cones (layerRefinedCanonicalSourceListing cache)
        (layerRefinedCanonicalPlan cones plan.focus plan.acyclic cache valid.plain)
        (layerRelativeRefinedValue (layerRefinedCanonicalValues cache)) key histogram :=
  layer_refined_production_cache_refined_complete_evaluation cones frees (layerRefinedCanonicalSourceListing cache)
    plan (layerRefinedCanonicalPlan cones plan.focus plan.acyclic cache valid.plain)
    value (layerRefinedCanonicalValues cache) idle
    (layer_refined_canonical_idle cones plan.focus plan.acyclic cache valid.plain) cache rep
    (layer_refined_canonical_prefix_rep cones plan.focus plan.acyclic ownerWidth cache valid) occupied
    (layer_refined_canonical_occupied cones plan.focus plan.acyclic ownerWidth cache valid) returns
    (layer_refined_canonical_return_invariant cones plan.focus plan.acyclic ownerWidth cache valid)
    (fun _ => rfl) key histogram

end ReducibleFlow.Formal

