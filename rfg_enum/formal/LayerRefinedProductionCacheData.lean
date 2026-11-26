module
public import LayerRefinedProductionPlainProjection
public import LayerPlainProductionRawRoot

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- Numerical refined cache: exact older degree/shot populations,
fresh previous physical count, cone masks and virtual-return status.
The virtual return is never inserted into the physical class list. -/
structure LayerRefinedProductionCacheData (C : Type u) where
  previousCones : C → Bool
  olderCones : C → Bool
  previousPhysical : Nat
  olderPhysical : LayerRefinedProductionClasses
  unplacedPhysical : Nat
  returnStatus : Nat

def layerRefinedProductionCachePlain (cache : LayerRefinedProductionCacheData C) :
    LayerPlainProductionCacheData C where
  previousCones := cache.previousCones
  olderCones := cache.olderCones
  previousPhysical := cache.previousPhysical
  olderPhysical := layerRefinedProductionPlainCounts cache.olderPhysical
  unplacedPhysical := cache.unplacedPhysical
  returnStatus := cache.returnStatus

def layerRefinedProductionCacheClasses (cache : LayerRefinedProductionCacheData C) :
    LayerRefinedProductionClasses :=
  layerRefinedProductionPreviousClasses cache.previousPhysical ++ cache.olderPhysical

def layerRefinedProductionCacheNext (old : LayerRefinedProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (merged : LayerRefinedProductionClasses)
    (pickedReturn : Bool) : LayerRefinedProductionCacheData C where
  previousCones := chosen
  olderCones c := old.previousCones c || old.olderCones c
  previousPhysical := fresh
  olderPhysical := merged
  unplacedPhysical := old.unplacedPhysical - fresh
  returnStatus := if pickedReturn then 2 else old.returnStatus

def layerRefinedProductionRootCache (C : Type u) (physical : Nat) (returnPresent : Bool) :
    LayerRefinedProductionCacheData C where
  previousCones := fun _ => false
  olderCones := fun _ => false
  previousPhysical := 0
  olderPhysical := []
  unplacedPhysical := physical
  returnStatus := if returnPresent then 1 else 0

def layerRefinedProductionCacheRemaining (cones : FiniteListing C)
    (cache : LayerRefinedProductionCacheData C) : Nat :=
  layerPlainProductionCacheRemaining cones (layerRefinedProductionCachePlain cache)

theorem layer_refined_production_cache_classes_total (cache : LayerRefinedProductionCacheData C) :
    layerRefinedProductionClassTotal (layerRefinedProductionCacheClasses cache) =
      cache.previousPhysical + layerRefinedProductionClassTotal cache.olderPhysical := by
  rw [layerRefinedProductionCacheClasses, layer_refined_production_class_total_append,
    layer_refined_production_previous_total]

theorem layer_refined_production_cache_classes_shots (cache : LayerRefinedProductionCacheData C) :
    layerRefinedProductionClassShots (layerRefinedProductionCacheClasses cache) =
      layerRefinedProductionClassShots cache.olderPhysical := by
  rw [layerRefinedProductionCacheClasses, layer_refined_production_class_shots_append,
    layer_refined_production_previous_shots, Nat.zero_add]

theorem layer_refined_production_cache_plain_next (old : LayerRefinedProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (merged : LayerRefinedProductionClasses) (pickedReturn : Bool) :
    layerRefinedProductionCachePlain (layerRefinedProductionCacheNext old chosen fresh merged pickedReturn) =
      layerPlainProductionCacheNext (layerRefinedProductionCachePlain old) chosen fresh
        (layerRefinedProductionPlainCounts merged) pickedReturn := rfl

theorem layer_refined_production_root_plain (physical : Nat) (returnPresent : Bool) :
    layerRefinedProductionCachePlain (layerRefinedProductionRootCache C physical returnPresent) =
      layerPlainProductionRootCache C physical returnPresent := rfl

theorem layer_refined_production_cache_data_ext (first second : LayerRefinedProductionCacheData C)
    (previous : first.previousCones = second.previousCones)
    (older : first.olderCones = second.olderCones)
    (previousPhysical : first.previousPhysical = second.previousPhysical)
    (olderPhysical : first.olderPhysical = second.olderPhysical)
    (unplaced : first.unplacedPhysical = second.unplacedPhysical)
    (returns : first.returnStatus = second.returnStatus) : first = second := by
  cases first
  cases second
  simp_all

theorem layer_refined_production_root_plain_valid (focus : C → Option C)
    (physical : Nat) (returnPresent : Bool) :
    LayerPlainProductionCacheValid focus
      (layerRefinedProductionCachePlain (layerRefinedProductionRootCache C physical returnPresent)) :=
  layer_plain_raw_root_cache_valid focus physical returnPresent

end ReducibleFlow.Formal

