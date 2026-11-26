module
public import LayerPlainProductionChildTable

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

def layerPlainProductionWeightedRecordTable [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) :
    FiniteWeightedTable (LayerPlainProductionRecord cones focus cache) :=
  (layerPlainProductionRecordListing cones focus cache).elements.map (fun record =>
    (record, (Binomial cache.unplacedPhysical record.val.snd.val : Int)))

/-- The complete uncoalesced transition dictionary, across every legal
selection record and all incoming/outgoing numeric cell choices. -/
def layerPlainProductionRawChildTable [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) :
    FiniteWeightedTable (LayerPlainProductionDescendingChild cones focus cache) :=
  weightedTableBind (layerPlainProductionWeightedRecordTable cones focus cache) (fun record =>
    if layerPlainProductionFedRecordCheck cones focus cache record.val = true then
      layerPlainProductionRecordChildTable cones focus cache valid record
    else [])

/-- Equal child cache AND equal output offset are merged before any
recursive child table is traversed. Concrete key equality is used,
and zero signed coefficients are removed after coalescing. -/
def layerPlainProductionCompactChildTable [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) :
    FiniteWeightedTable (LayerPlainProductionDescendingChild cones focus cache) :=
  letI := layerPlainProductionDescendingChildDecidableEq cones focus cache
  weightedTableCompact (layerPlainProductionRawChildTable cones focus cache valid)

theorem layer_plain_raw_child_table_observation [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (lookup : LayerPlainProductionLookup focus) (key : Nat × Nat × Bool) :
    weightedTableObservation (layerPlainProductionRawChildTable cones focus cache valid)
      (layerPlainProductionChildObservation cones focus cache lookup key) =
      layerPlainProductionPrunedLookupStep cones focus cache valid lookup key := by
  unfold layerPlainProductionRawChildTable
  rw [weighted_table_bind_observation]
  unfold layerPlainProductionWeightedRecordTable weightedTableObservation layerPlainProductionPrunedLookupStep
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro record _
  dsimp only [Function.comp_def]
  by_cases fed : layerPlainProductionFedRecordCheck cones focus cache record.val = true
  · rw [if_pos fed, if_pos fed]
    exact congrArg (fun value => (Binomial cache.unplacedPhysical record.val.snd.val : Int) * value)
      (layer_plain_record_child_table_observation cones focus cache valid record lookup key)
  · rw [if_neg fed, if_neg fed]
    exact Int.mul_zero _

theorem layer_plain_compact_child_table_observation [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (lookup : LayerPlainProductionLookup focus) (key : Nat × Nat × Bool) :
    weightedTableObservation (layerPlainProductionCompactChildTable cones focus cache valid)
      (layerPlainProductionChildObservation cones focus cache lookup key) =
      layerPlainProductionPrunedLookupStep cones focus cache valid lookup key := by
  letI := layerPlainProductionDescendingChildDecidableEq cones focus cache
  unfold layerPlainProductionCompactChildTable
  rw [weighted_table_compact_observation]
  exact layer_plain_raw_child_table_observation cones focus cache valid lookup key

/-- The actual complete scalar recurrence can coalesce all transition
derivations first, without weakening any continuation equality. -/
theorem layer_plain_recursive_compact_transition_equation [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (key : Nat × Nat × Bool) :
    layerPlainProductionRecursiveLookup cones focus cache valid key =
      layerPlainProductionZeroLookup cones cache key +
        weightedTableObservation (layerPlainProductionCompactChildTable cones focus cache valid)
          (layerPlainProductionChildObservation cones focus cache (layerPlainProductionRecursiveLookup cones focus) key) := by
  rw [layer_plain_compact_child_table_observation]
  exact layer_plain_recursive_lookup_recurrence cones focus acyclic cache valid key

end ReducibleFlow.Formal

