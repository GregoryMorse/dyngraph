module
public import LayerRefinedProductionCacheTerminal
public import LayerPlainProductionCacheKey

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- Exact finite-field encoding of a refined cache. No function
equality, hash equivalence or truncated histogram enters the key. -/
structure LayerRefinedProductionCacheKey where
  previousMask : List Bool
  olderMask : List Bool
  previousPhysical : Nat
  olderPhysical : LayerRefinedProductionClasses
  unplacedPhysical : Nat
  returnStatus : Nat
deriving DecidableEq

def layerRefinedProductionEncodeCache (cones : FiniteListing C)
    (cache : LayerRefinedProductionCacheData C) : LayerRefinedProductionCacheKey :=
  ⟨cones.elements.map cache.previousCones, cones.elements.map cache.olderCones,
    cache.previousPhysical, cache.olderPhysical, cache.unplacedPhysical, cache.returnStatus⟩

theorem layer_refined_production_encode_cache_injective (cones : FiniteListing C)
    (first second : LayerRefinedProductionCacheData C)
    (same : layerRefinedProductionEncodeCache cones first = layerRefinedProductionEncodeCache cones second) :
    first = second := by
  apply layer_refined_production_cache_data_ext
  · funext c
    exact list_map_equal_at_member cones.elements first.previousCones second.previousCones
      (congrArg LayerRefinedProductionCacheKey.previousMask same) c (cones.complete c)
  · funext c
    exact list_map_equal_at_member cones.elements first.olderCones second.olderCones
      (congrArg LayerRefinedProductionCacheKey.olderMask same) c (cones.complete c)
  · exact congrArg LayerRefinedProductionCacheKey.previousPhysical same
  · exact congrArg LayerRefinedProductionCacheKey.olderPhysical same
  · exact congrArg LayerRefinedProductionCacheKey.unplacedPhysical same
  · exact congrArg LayerRefinedProductionCacheKey.returnStatus same

def layerRefinedProductionCacheDecidableEq (cones : FiniteListing C) :
    DecidableEq (LayerRefinedProductionCacheData C) := fun first second =>
  if same : layerRefinedProductionEncodeCache cones first = layerRefinedProductionEncodeCache cones second then
    isTrue (layer_refined_production_encode_cache_injective cones first second same)
  else isFalse (fun equal => same (congrArg (layerRefinedProductionEncodeCache cones) equal))

abbrev LayerRefinedProductionDescendingChild (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (parent : LayerRefinedProductionCacheData C) :=
  {data : LayerRefinedProductionCacheData C × (Nat × Nat × Bool) //
    LayerRefinedProductionCacheValid cones focus ownerWidth data.fst ∧
      layerRefinedProductionCacheRemaining cones data.fst < layerRefinedProductionCacheRemaining cones parent}

def layerRefinedProductionDescendingChildDecidableEq (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (parent : LayerRefinedProductionCacheData C) :
    DecidableEq (LayerRefinedProductionDescendingChild cones focus ownerWidth parent) := by
  letI := layerRefinedProductionCacheDecidableEq cones
  infer_instance

end ReducibleFlow.Formal

