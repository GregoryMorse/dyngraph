module
public import LayerProductionSourceCheckedRecords
public import LayerRefinedProductionPrunedTransition

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

/-- Concrete mask-word/count/return loop of the displayed refined
transition, including the no-previous-source guard before row construction. -/
def layerProductionSourceRefinedChildTable (size : Nat) (focus : Fin size → Option (Fin size))
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData (Fin size))
    (valid : LayerRefinedProductionCacheValid (finListing size) focus ownerWidth cache) :
    FiniteWeightedTable (LayerRefinedProductionDescendingChild (finListing size) focus ownerWidth cache) :=
  let plain := layerRefinedProductionCachePlain cache
  weightedTableBind
    ((layerProductionSourceRecordListing size focus plain).elements.map
      (fun record => (record, (Binomial cache.unplacedPhysical record.val.snd.val : Int))))
    (fun record =>
      let decoded := (layerProductionSourceRecordLabels size focus plain).forward record
      if layerPlainProductionFedRecordCheck (finListing size) focus plain decoded.val = true then
        layerRefinedProductionRecordChildTable (finListing size) focus ownerWidth cache valid decoded
      else [])

/-- All full cache/offset child observations survive source decoding.
The result is sensitive to signed weights and arbitrary future tables. -/
theorem layer_production_source_refined_child_observation (size : Nat)
    (focus : Fin size → Option (Fin size)) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData (Fin size))
    (valid : LayerRefinedProductionCacheValid (finListing size) focus ownerWidth cache)
    (observe : LayerRefinedProductionDescendingChild (finListing size) focus ownerWidth cache → Int) :
    weightedTableObservation (layerProductionSourceRefinedChildTable size focus ownerWidth cache valid) observe =
      weightedTableObservation (layerRefinedProductionPrunedChildTable (finListing size) focus ownerWidth cache valid)
        observe := by
  rw [layer_refined_production_pruned_child_observation]
  unfold layerProductionSourceRefinedChildTable
  rw [weighted_table_bind_observation]
  unfold weightedTableObservation
  rw [List.map_map]
  have decoded := layer_production_source_record_sum size focus (layerRefinedProductionCachePlain cache)
    (fun record => if layerPlainProductionFedRecordCheck (finListing size) focus
        (layerRefinedProductionCachePlain cache) record.val = true then
      (Binomial cache.unplacedPhysical record.val.snd.val : Int) *
        weightedTableObservation (layerRefinedProductionRecordChildTable (finListing size) focus ownerWidth cache valid record)
          observe
      else 0)
  refine Eq.trans ?_ decoded
  apply congrArg List.sum
  apply List.map_congr_left
  intro record _
  dsimp only [Function.comp_def]
  split
  · rfl
  · exact Int.mul_zero _

/-- The complete original refined evaluator obeys the concrete
word-loop recurrence at every valid cache and full histogram. The child
callback retains the exact stored-shot and Boolean-OR key offsets. -/
theorem layer_production_source_refined_recursive_equation (size : Nat)
    (focus : Fin size → Option (Fin size))
    (acyclic : Acyclic (fun first second => focus first = some second)) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData (Fin size))
    (valid : LayerRefinedProductionCacheValid (finListing size) focus ownerWidth cache)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableObservation (layerRefinedProductionRecursiveTable (finListing size) focus ownerWidth cache valid)
      (layerRefinedProductionOutputTest key histogram) =
      weightedTableObservation (layerRefinedProductionZeroTable (finListing size) cache)
        (layerRefinedProductionOutputTest key histogram) +
      weightedTableObservation (layerProductionSourceRefinedChildTable size focus ownerWidth cache valid)
        (layerRefinedProductionRecursiveChildObservation (finListing size) focus ownerWidth cache key histogram) := by
  rw [layer_production_source_refined_child_observation]
  exact layer_refined_production_pruned_recursive_equation (finListing size) focus acyclic ownerWidth cache valid key histogram

end ReducibleFlow.Formal

