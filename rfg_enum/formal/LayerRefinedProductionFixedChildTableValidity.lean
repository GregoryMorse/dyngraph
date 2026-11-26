module
public import LayerRefinedProductionChildCacheIdentification

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

theorem layer_refined_production_normalize_plain (cache : LayerRefinedProductionCacheData C)
    (cap : Nat) (bounded : LayerRefinedProductionClassesBounded cache.olderPhysical cap) :
    layerRefinedProductionCachePlain (layerRefinedProductionNormalizeOlderCache cache cap) =
      layerRefinedProductionCachePlain cache :=
  layer_plain_cache_data_ext _ _ rfl rfl rfl
    (funext (layer_refined_production_canonical_plain_counts cap cache.olderPhysical bounded)) rfl rfl

theorem layer_refined_production_normalize_cache_valid (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache) :
    LayerRefinedProductionCacheValid cones focus ownerWidth
      (layerRefinedProductionNormalizeOlderCache cache
        (ownerWidth - layerRefinedProductionCacheRemaining cones cache)) := by
  constructor
  · rw [layer_refined_production_normalize_plain cache _ valid.degreeBound]
    exact valid.plain
  · exact layer_refined_production_canonical_positive _ _
  · exact layer_refined_production_canonical_unique _ _
  · exact layer_refined_production_canonical_return_support _ _ _ valid.returnSupport
  · exact valid.remainingBound
  · exact layer_refined_production_canonical_bound _ _

/-- All concrete dictionary entries, not just accepted or positive
branches, satisfy the complete numerical child guard. -/
theorem layer_refined_production_fixed_child_table_valid (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn)
    (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool)
    (previousBound : previousTargets ≤ layerPlainProductionSelectedSize cones chosen fresh pickedReturn)
    (olderBound : olderTargets ≤ layerPlainProductionSelectedSize cones chosen fresh pickedReturn)
    (previousEligible : previousReturn = true → pickedReturn = true)
    (olderEligible : olderReturn = true → pickedReturn = true) :
    WeightedTableKeyProperty
      (fun key => LayerRefinedProductionCacheValid cones focus ownerWidth
        (layerRefinedProductionCacheNext cache chosen fresh key.fst pickedReturn))
      (layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
        previousTargets olderTargets previousReturn olderReturn) := by
  unfold layerRefinedProductionFixedChildClassTable
  apply weighted_table_compact_key_property
  apply weighted_table_pushforward_key_property
  intro entry member
  have child := layer_refined_production_cache_class_next_valid cones focus ownerWidth cache valid
    chosen fresh pickedReturn legal previousTargets olderTargets previousReturn olderReturn
    previousBound olderBound previousEligible olderEligible entry member
  exact layer_refined_production_normalize_cache_valid cones focus ownerWidth _ child

theorem layer_refined_production_fixed_child_table_canonical (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn)
    (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool)
    (previousBound : previousTargets ≤ layerPlainProductionSelectedSize cones chosen fresh pickedReturn)
    (olderBound : olderTargets ≤ layerPlainProductionSelectedSize cones chosen fresh pickedReturn)
    (previousEligible : previousReturn = true → pickedReturn = true)
    (olderEligible : olderReturn = true → pickedReturn = true) :
    WeightedTableKeyProperty
      (fun key => layerRefinedProductionCanonicalClasses
        (layerRefinedProductionFixedChildCap cones ownerWidth cache chosen fresh pickedReturn) key.fst = key.fst)
      (layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
        previousTargets olderTargets previousReturn olderReturn) := by
  unfold layerRefinedProductionFixedChildClassTable
  apply weighted_table_compact_key_property
  apply weighted_table_pushforward_key_property
  intro entry member
  exact layer_refined_production_canonical_idempotent _ entry.fst.fst
    (layer_refined_production_class_emission_fixed_child_bound cones focus ownerWidth cache valid
      chosen fresh pickedReturn legal previousTargets olderTargets previousReturn olderReturn
      previousBound olderBound previousEligible olderEligible entry member)

end ReducibleFlow.Formal


