module
public import LayerRefinedProductionRecordLabels

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- One checked selection record uses the initial singleton or the full
signed incoming/class dictionary. Both carry strict cache depletion. -/
def layerRefinedProductionRecordChildTable [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (record : LayerPlainProductionRecord cones focus (layerRefinedProductionCachePlain cache)) :
    FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth cache) :=
  let chosen := record.val.fst.fst
  let fresh := record.val.snd.val
  let pickedReturn := record.val.fst.snd
  let legal := layer_plain_cache_record_legal cones focus (layerRefinedProductionCachePlain cache) record
  if layerPlainProductionCacheFirstCheck cones (layerRefinedProductionCachePlain cache) = true then
    [(layerRefinedProductionInitialChild cones focus ownerWidth cache valid chosen fresh pickedReturn legal, 1)]
  else
    layerRefinedProductionCompactIncomingChildTable cones focus ownerWidth cache valid chosen fresh
      pickedReturn legal

def layerRefinedProductionWeightedRecordTable [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (cache : LayerRefinedProductionCacheData C) :
    FiniteWeightedTable (LayerPlainProductionRecord cones focus (layerRefinedProductionCachePlain cache)) :=
  (layerPlainProductionRecordListing cones focus (layerRefinedProductionCachePlain cache)).elements.map
    (fun record => (record, (Binomial cache.unplacedPhysical record.val.snd.val : Int)))

/-- Full graph-free transition table over independently checked cone,
return and fresh-count records, with their exact label multiplicities. -/
def layerRefinedProductionRawChildTable [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache) :
    FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth cache) :=
  weightedTableBind (layerRefinedProductionWeightedRecordTable cones focus cache)
    (layerRefinedProductionRecordChildTable cones focus ownerWidth cache valid)

/-- Complete cache and three-counter offset equality coalesces the
whole selection loop before a recursive child continuation is read. -/
def layerRefinedProductionCompactChildTable [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache) :
    FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth cache) :=
  letI := layerRefinedProductionDescendingChildDecidableEq cones focus ownerWidth cache
  weightedTableCompact (layerRefinedProductionRawChildTable cones focus ownerWidth cache valid)

theorem layer_refined_production_raw_child_table_observation [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (observe : LayerRefinedProductionDescendingChild cones focus ownerWidth cache → Int) :
    weightedTableObservation (layerRefinedProductionRawChildTable cones focus ownerWidth cache valid) observe =
    ((layerPlainProductionRecordListing cones focus (layerRefinedProductionCachePlain cache)).elements.map
      (fun record => (Binomial cache.unplacedPhysical record.val.snd.val : Int) *
        weightedTableObservation (layerRefinedProductionRecordChildTable cones focus ownerWidth cache valid record)
          observe)).sum := by
  unfold layerRefinedProductionRawChildTable
  rw [weighted_table_bind_observation]
  unfold layerRefinedProductionWeightedRecordTable weightedTableObservation
  rw [List.map_map]
  rfl

theorem layer_refined_production_compact_child_table_observation [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (observe : LayerRefinedProductionDescendingChild cones focus ownerWidth cache → Int) :
    weightedTableObservation (layerRefinedProductionCompactChildTable cones focus ownerWidth cache valid) observe =
    ((layerPlainProductionRecordListing cones focus (layerRefinedProductionCachePlain cache)).elements.map
      (fun record => (Binomial cache.unplacedPhysical record.val.snd.val : Int) *
        weightedTableObservation (layerRefinedProductionRecordChildTable cones focus ownerWidth cache valid record)
          observe)).sum := by
  letI := layerRefinedProductionDescendingChildDecidableEq cones focus ownerWidth cache
  unfold layerRefinedProductionCompactChildTable
  rw [weighted_table_compact_observation]
  exact layer_refined_production_raw_child_table_observation cones focus ownerWidth cache valid observe

end ReducibleFlow.Formal

