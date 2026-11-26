module
public import LayerProductionSourceCheckedRecords
public import LayerPlainProductionTransitionTable

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def layerProductionSourcePlainChildTable (size : Nat) (focus : Fin size → Option (Fin size))
    (cache : LayerPlainProductionCacheData (Fin size)) (valid : LayerPlainProductionCacheValid focus cache) :
    FiniteWeightedTable (LayerPlainProductionDescendingChild (finListing size) focus cache) :=
  weightedTableBind
    ((layerProductionSourceRecordListing size focus cache).elements.map
      (fun record => (record, (Binomial cache.unplacedPhysical record.val.snd.val : Int))))
    (fun record =>
      let decoded := (layerProductionSourceRecordLabels size focus cache).forward record
      if layerPlainProductionFedRecordCheck (finListing size) focus cache decoded.val = true then
        layerPlainProductionRecordChildTable (finListing size) focus cache valid decoded
      else [])

/-- The concrete source loop preserves every signed child observation,
including complete cache and accumulated-key offsets, after compaction. -/
theorem layer_production_source_plain_child_observation (size : Nat)
    (focus : Fin size → Option (Fin size)) (cache : LayerPlainProductionCacheData (Fin size))
    (valid : LayerPlainProductionCacheValid focus cache)
    (observe : LayerPlainProductionDescendingChild (finListing size) focus cache → Int) :
    weightedTableObservation (layerProductionSourcePlainChildTable size focus cache valid) observe =
      weightedTableObservation (layerPlainProductionCompactChildTable (finListing size) focus cache valid) observe := by
  letI := layerPlainProductionDescendingChildDecidableEq (finListing size) focus cache
  unfold layerPlainProductionCompactChildTable
  rw [weighted_table_compact_observation]
  unfold layerProductionSourcePlainChildTable layerPlainProductionRawChildTable
  rw [weighted_table_bind_observation, weighted_table_bind_observation]
  unfold layerPlainProductionWeightedRecordTable weightedTableObservation
  rw [List.map_map, List.map_map]
  exact layer_production_source_record_sum size focus cache (fun record =>
    (Binomial cache.unplacedPhysical record.val.snd.val : Int) *
      weightedTableObservation
        (if layerPlainProductionFedRecordCheck (finListing size) focus cache record.val = true then
          layerPlainProductionRecordChildTable (finListing size) focus cache valid record else []) observe)

/-- The original plain count obeys the complete displayed source-word
recurrence, with first-layer, no-previous-source and terminal rules retained. -/
theorem layer_production_source_plain_recursive_equation (size : Nat)
    (focus : Fin size → Option (Fin size))
    (acyclic : Acyclic (fun first second => focus first = some second))
    (cache : LayerPlainProductionCacheData (Fin size)) (valid : LayerPlainProductionCacheValid focus cache)
    (key : Nat × Nat × Bool) :
    layerPlainProductionRecursiveLookup (finListing size) focus cache valid key =
      layerPlainProductionZeroLookup (finListing size) cache key +
        weightedTableObservation (layerProductionSourcePlainChildTable size focus cache valid)
          (layerPlainProductionChildObservation (finListing size) focus cache
            (layerPlainProductionRecursiveLookup (finListing size) focus) key) := by
  rw [layer_production_source_plain_child_observation]
  exact layer_plain_recursive_compact_transition_equation (finListing size) focus acyclic cache valid key

end ReducibleFlow.Formal

