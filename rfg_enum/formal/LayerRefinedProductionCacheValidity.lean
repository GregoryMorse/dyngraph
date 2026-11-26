module
public import LayerRefinedProductionBothDegreeSupport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- The owner width bounds all placements. Exact older degrees use
only already depleted placements; this is a proved support domain. -/
structure LayerRefinedProductionCacheValid (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C) : Prop where
  plain : LayerPlainProductionCacheValid focus (layerRefinedProductionCachePlain cache)
  positive : LayerRefinedProductionClassesPositive cache.olderPhysical
  unique : LayerRefinedProductionClassesUnique cache.olderPhysical
  returnSupport : LayerRefinedProductionClassReturnSupport cache.olderPhysical cache.returnStatus
  remainingBound : layerRefinedProductionCacheRemaining cones cache ≤ ownerWidth
  degreeBound : LayerRefinedProductionClassesBounded cache.olderPhysical
    (ownerWidth - layerRefinedProductionCacheRemaining cones cache)

def layerRefinedProductionCachePhysicalTotal (cache : LayerRefinedProductionCacheData C) : Nat :=
  cache.previousPhysical + layerRefinedProductionClassTotal cache.olderPhysical + cache.unplacedPhysical

def layerRefinedProductionCacheClassTable (cones : FiniteListing C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C) (previousTargets olderTargets : Nat)
    (previousReturn olderReturn : Bool) : FiniteWeightedTable LayerRefinedProductionClassKey :=
  layerRefinedProductionCanonicalBothClassesTable
    (ownerWidth - layerRefinedProductionCacheRemaining cones cache)
    (layerRefinedProductionPreviousClasses cache.previousPhysical) cache.olderPhysical
    previousTargets olderTargets previousReturn olderReturn

theorem layer_refined_production_owner_degree_budget (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (remainingBound : layerRefinedProductionCacheRemaining cones cache ≤ ownerWidth)
    (chosen : C → Bool) (fresh : Nat) (merged : LayerRefinedProductionClasses) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn) (targets : Nat)
    (targetBound : targets ≤ layerPlainProductionSelectedSize cones chosen fresh pickedReturn) :
    ownerWidth - layerRefinedProductionCacheRemaining cones cache + targets ≤
      ownerWidth - layerRefinedProductionCacheRemaining cones
        (layerRefinedProductionCacheNext cache chosen fresh merged pickedReturn) := by
  have balance := layer_refined_production_cache_remaining_balance cones focus cache
    chosen fresh merged pickedReturn legal
  omega

theorem layer_refined_production_cache_class_table_support (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool) :
    WeightedTableKeyProperty (LayerRefinedProductionClassKeyValid (layerRefinedProductionCacheClasses cache))
      (layerRefinedProductionCacheClassTable cones ownerWidth cache
        previousTargets olderTargets previousReturn olderReturn) := by
  have previousBound := layer_refined_production_classes_bound_mono _ 0
    (ownerWidth - layerRefinedProductionCacheRemaining cones cache)
    (layer_refined_production_previous_bound cache.previousPhysical) (Nat.zero_le _)
  exact layer_refined_production_canonical_both_classes_support _ _ _ previousBound valid.degreeBound
    previousTargets olderTargets previousReturn olderReturn

/-- Supported numerical emissions preserve the complete cache guard.
Eligibility and target bounds are explicit local packet obligations,
not postulated properties of the emitted dictionary. -/
theorem layer_refined_production_cache_class_next_valid (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn)
    (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool)
    (previousTargetBound : previousTargets ≤ layerPlainProductionSelectedSize cones chosen fresh pickedReturn)
    (olderTargetBound : olderTargets ≤ layerPlainProductionSelectedSize cones chosen fresh pickedReturn)
    (previousEligible : previousReturn = true → pickedReturn = true)
    (olderEligible : olderReturn = true → pickedReturn = true)
    (entry : LayerRefinedProductionClassKey × Int)
    (member : entry ∈ layerRefinedProductionCacheClassTable cones ownerWidth cache
      previousTargets olderTargets previousReturn olderReturn) :
    LayerRefinedProductionCacheValid cones focus ownerWidth
      (layerRefinedProductionCacheNext cache chosen fresh entry.fst.fst pickedReturn) := by
  have shape := layer_refined_production_canonical_both_classes_shape _
    (layerRefinedProductionPreviousClasses cache.previousPhysical) cache.olderPhysical
    previousTargets olderTargets previousReturn olderReturn entry member
  have oldSupport := layer_refined_production_return_support_next_status _ cache.returnStatus
    pickedReturn valid.returnSupport
  have returnSupport := layer_refined_production_canonical_both_classes_return_support _
    (layerRefinedProductionPreviousClasses cache.previousPhysical) cache.olderPhysical
    previousTargets olderTargets previousReturn olderReturn (if pickedReturn then 2 else cache.returnStatus)
    (layer_refined_production_previous_return_support _ _) oldSupport
    (fun hit => by simp [previousEligible hit]) (fun hit => by simp [olderEligible hit]) entry member
  have decreases := layer_refined_production_cache_next_decreases cones focus cache
    chosen fresh entry.fst.fst pickedReturn legal
  have maxBound : max previousTargets olderTargets ≤
      layerPlainProductionSelectedSize cones chosen fresh pickedReturn :=
    Nat.max_le.mpr ⟨previousTargetBound, olderTargetBound⟩
  have degreeBudget := layer_refined_production_owner_degree_budget cones focus ownerWidth cache
    valid.remainingBound chosen fresh entry.fst.fst pickedReturn legal _ maxBound
  constructor
  · exact layer_refined_production_cache_next_plain_valid focus cache valid.plain
      chosen fresh entry.fst.fst pickedReturn legal
  · exact shape.1
  · exact shape.2.1
  · exact returnSupport
  · have parentBound := valid.remainingBound
    omega
  · exact layer_refined_production_classes_bound_mono _ _ _ shape.2.2 degreeBudget

theorem layer_refined_production_cache_class_physical_conservation (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn)
    (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool)
    (entry : LayerRefinedProductionClassKey × Int)
    (member : entry ∈ layerRefinedProductionCacheClassTable cones ownerWidth cache
      previousTargets olderTargets previousReturn olderReturn) :
    layerRefinedProductionCachePhysicalTotal
      (layerRefinedProductionCacheNext cache chosen fresh entry.fst.fst pickedReturn) =
        layerRefinedProductionCachePhysicalTotal cache := by
  have support := layer_refined_production_cache_class_table_support cones focus ownerWidth cache valid
    previousTargets olderTargets previousReturn olderReturn entry member
  have mass := support.1
  rw [layer_refined_production_cache_classes_total] at mass
  have freshBound := legal.freshBound
  change fresh ≤ cache.unplacedPhysical at freshBound
  unfold layerRefinedProductionCachePhysicalTotal
  dsimp only [layerRefinedProductionCacheNext]
  omega

theorem layer_refined_production_cache_class_stored_shots (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool)
    (entry : LayerRefinedProductionClassKey × Int)
    (member : entry ∈ layerRefinedProductionCacheClassTable cones ownerWidth cache
      previousTargets olderTargets previousReturn olderReturn) :
    layerRefinedProductionClassShots entry.fst.fst =
      layerRefinedProductionClassShots cache.olderPhysical + entry.fst.snd := by
  have support := layer_refined_production_cache_class_table_support cones focus ownerWidth cache valid
    previousTargets olderTargets previousReturn olderReturn entry member
  simpa only [layer_refined_production_cache_classes_shots] using support.2

theorem layer_refined_production_raw_root_valid (cones : FiniteListing C)
    (focus : C → Option C) (physical : Nat) (returnPresent : Bool) :
    LayerRefinedProductionCacheValid cones focus
      (layerRefinedProductionCacheRemaining cones (layerRefinedProductionRootCache C physical returnPresent))
      (layerRefinedProductionRootCache C physical returnPresent) := by
  constructor
  · exact layer_refined_production_root_plain_valid focus physical returnPresent
  · intro entry member; cases member
  · exact List.Pairwise.nil
  · intro entry member; cases member
  · exact Nat.le_refl _
  · intro entry member; cases member

end ReducibleFlow.Formal

