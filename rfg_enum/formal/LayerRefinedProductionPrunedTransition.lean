module
public import LayerRefinedProductionUnfedComplete

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- The displayed no-previous-physical-source shortcut is applied
before constructing incoming/class rows for each checked record. -/
def layerRefinedProductionPrunedRawChildTable [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache) :
    FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth cache) :=
  weightedTableBind (layerRefinedProductionWeightedRecordTable cones focus cache) (fun record =>
    if layerPlainProductionFedRecordCheck cones focus (layerRefinedProductionCachePlain cache) record.val = true then
      layerRefinedProductionRecordChildTable cones focus ownerWidth cache valid record
    else [])

def layerRefinedProductionPrunedChildTable [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache) :
    FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth cache) :=
  letI := layerRefinedProductionDescendingChildDecidableEq cones focus ownerWidth cache
  weightedTableCompact (layerRefinedProductionPrunedRawChildTable cones focus ownerWidth cache valid)

theorem layer_refined_production_pruned_raw_child_observation [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (observe : LayerRefinedProductionDescendingChild cones focus ownerWidth cache → Int) :
    weightedTableObservation (layerRefinedProductionPrunedRawChildTable cones focus ownerWidth cache valid) observe =
    ((layerPlainProductionRecordListing cones focus (layerRefinedProductionCachePlain cache)).elements.map
      (fun record => if layerPlainProductionFedRecordCheck cones focus (layerRefinedProductionCachePlain cache)
          record.val = true then
        (Binomial cache.unplacedPhysical record.val.snd.val : Int) *
          weightedTableObservation (layerRefinedProductionRecordChildTable cones focus ownerWidth cache valid record)
            observe
      else 0)).sum := by
  unfold layerRefinedProductionPrunedRawChildTable
  rw [weighted_table_bind_observation]
  unfold layerRefinedProductionWeightedRecordTable weightedTableObservation
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro record _
  dsimp only [Function.comp_def]
  split
  · rfl
  · exact Int.mul_zero _

theorem layer_refined_production_pruned_child_observation [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (observe : LayerRefinedProductionDescendingChild cones focus ownerWidth cache → Int) :
    weightedTableObservation (layerRefinedProductionPrunedChildTable cones focus ownerWidth cache valid) observe =
    ((layerPlainProductionRecordListing cones focus (layerRefinedProductionCachePlain cache)).elements.map
      (fun record => if layerPlainProductionFedRecordCheck cones focus (layerRefinedProductionCachePlain cache)
          record.val = true then
        (Binomial cache.unplacedPhysical record.val.snd.val : Int) *
          weightedTableObservation (layerRefinedProductionRecordChildTable cones focus ownerWidth cache valid record)
            observe
      else 0)).sum := by
  letI := layerRefinedProductionDescendingChildDecidableEq cones focus ownerWidth cache
  unfold layerRefinedProductionPrunedChildTable
  rw [weighted_table_compact_observation]
  exact layer_refined_production_pruned_raw_child_observation cones focus ownerWidth cache valid observe

/-- Pruning preserves the complete native child contribution at every
full histogram and key, including signed cancellation before recursion. -/
theorem layer_refined_production_pruned_complete_child_observation [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableObservation (layerRefinedProductionPrunedChildTable cones focus ownerWidth cache valid)
      (layerRefinedProductionRecursiveChildObservation cones focus ownerWidth cache key histogram) =
    weightedTableObservation (layerRefinedProductionCompactChildTable cones focus ownerWidth cache valid)
      (layerRefinedProductionRecursiveChildObservation cones focus ownerWidth cache key histogram) := by
  rw [layer_refined_production_pruned_child_observation,
    layer_refined_production_compact_child_table_observation]
  apply congrArg List.sum
  apply List.map_congr_left
  intro record _
  split
  · rfl
  · rename_i rejected
    rw [layer_refined_production_rejected_record_complete_zero cones focus acyclic ownerWidth cache valid
      record rejected key histogram, Int.mul_zero]

/-- The complete count obeys the displayed pruned terminal/child loop,
with the same numerical key shifts and complete histogram continuation. -/
theorem layer_refined_production_pruned_recursive_equation [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableObservation (layerRefinedProductionRecursiveTable cones focus ownerWidth cache valid)
      (layerRefinedProductionOutputTest key histogram) =
    weightedTableObservation (layerRefinedProductionZeroTable cones cache)
      (layerRefinedProductionOutputTest key histogram) +
    weightedTableObservation (layerRefinedProductionPrunedChildTable cones focus ownerWidth cache valid)
      (layerRefinedProductionRecursiveChildObservation cones focus ownerWidth cache key histogram) := by
  rw [layer_refined_production_pruned_complete_child_observation cones focus acyclic ownerWidth cache valid
    key histogram]
  exact layer_refined_production_recursive_table_equation cones focus ownerWidth cache valid key histogram

end ReducibleFlow.Formal

