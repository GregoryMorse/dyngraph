module
public import LayerPlainProductionRawRoot

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {A : Type u} {B : Type w}

/-- Concrete dictionary key for the six-field cache. Boolean masks
are written in the fixed cone-list order; the two older degree classes
are separate numeric coordinates. -/
structure LayerPlainProductionCacheKey where
  previousMask : List Bool
  olderMask : List Bool
  previousPhysical : Nat
  olderZero : Nat
  olderPositive : Nat
  unplacedPhysical : Nat
  returnStatus : Nat
deriving DecidableEq

def layerPlainProductionEncodeCache (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : LayerPlainProductionCacheKey :=
  ⟨cones.elements.map cache.previousCones, cones.elements.map cache.olderCones,
    cache.previousPhysical, cache.olderPhysical false, cache.olderPhysical true,
    cache.unplacedPhysical, cache.returnStatus⟩

theorem list_map_equal_at_member (entries : List A) (first second : A → B)
    (same : entries.map first = entries.map second) (a : A) (member : a ∈ entries) : first a = second a := by
  induction entries with
  | nil => cases member
  | cons head tail ih =>
    change first head :: tail.map first = second head :: tail.map second at same
    have split := List.cons.inj same
    rcases List.mem_cons.mp member with equal | inside
    · exact equal ▸ split.1
    · exact ih split.2 inside

/-- Key equality reflects equality of the entire cache, not just a
hash match or an equality of aggregate populations. -/
theorem layer_plain_encode_cache_injective (cones : FiniteListing C)
    (first second : LayerPlainProductionCacheData C)
    (same : layerPlainProductionEncodeCache cones first = layerPlainProductionEncodeCache cones second) :
    first = second := by
  apply layer_plain_cache_data_ext
  · funext c
    exact list_map_equal_at_member cones.elements first.previousCones second.previousCones
      (congrArg LayerPlainProductionCacheKey.previousMask same) c (cones.complete c)
  · funext c
    exact list_map_equal_at_member cones.elements first.olderCones second.olderCones
      (congrArg LayerPlainProductionCacheKey.olderMask same) c (cones.complete c)
  · exact congrArg LayerPlainProductionCacheKey.previousPhysical same
  · funext bit
    cases bit with
    | false => exact congrArg LayerPlainProductionCacheKey.olderZero same
    | true => exact congrArg LayerPlainProductionCacheKey.olderPositive same
  · exact congrArg LayerPlainProductionCacheKey.unplacedPhysical same
  · exact congrArg LayerPlainProductionCacheKey.returnStatus same

def layerPlainProductionCacheDecidableEq (cones : FiniteListing C) :
    DecidableEq (LayerPlainProductionCacheData C) := fun first second =>
  if same : layerPlainProductionEncodeCache cones first = layerPlainProductionEncodeCache cones second then
    isTrue (layer_plain_encode_cache_injective cones first second same)
  else isFalse (fun equal => same (congrArg (layerPlainProductionEncodeCache cones) equal))

/-- A compiled child carries its exact key offset and the proved legal
cache/depletion conditions. Those proofs erase in executable code. -/
abbrev LayerPlainProductionDescendingChild (cones : FiniteListing C)
    (focus : C → Option C) (parent : LayerPlainProductionCacheData C) :=
  {data : LayerPlainProductionCacheData C × (Nat × Nat × Bool) //
    LayerPlainProductionCacheValid focus data.fst ∧
      layerPlainProductionCacheRemaining cones data.fst < layerPlainProductionCacheRemaining cones parent}

def layerPlainProductionDescendingChildDecidableEq (cones : FiniteListing C)
    (focus : C → Option C) (parent : LayerPlainProductionCacheData C) :
    DecidableEq (LayerPlainProductionDescendingChild cones focus parent) := by
  letI := layerPlainProductionCacheDecidableEq cones
  infer_instance

end ReducibleFlow.Formal


