module
public import LayerPlainProductionFuelLookup

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- Only legal, strictly depleted child caches can be queried by a
class branch, even when the numeric source row has zero signed weight. -/
theorem layer_plain_class_lookup_smaller_congr [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn)
    (summary : LayerPlainRegimeSummary) (first second : LayerPlainProductionLookup focus)
    (same : ∀ child childValid leaf, layerPlainProductionCacheRemaining cones child <
      layerPlainProductionCacheRemaining cones cache → first child childValid leaf = second child childValid leaf)
    (key : Nat × Nat × Bool) :
    layerPlainProductionClassLookupStep cones focus cache valid chosen fresh pickedReturn legal summary first key =
      layerPlainProductionClassLookupStep cones focus cache valid chosen fresh pickedReturn legal summary second key := by
  unfold layerPlainProductionClassLookupStep weightedTableObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  apply congrArg (fun value => entry.snd * value)
  apply layer_plain_shift_lookup_congr
  intro leaf
  apply same
  exact layer_plain_cache_next_decreases cones focus cache chosen fresh
    (fun positive => layerPlainProductionClassLookup entry.fst.fst positive) pickedReturn legal

theorem layer_plain_record_lookup_smaller_congr [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (record : LayerPlainProductionRecord cones focus cache) (first second : LayerPlainProductionLookup focus)
    (same : ∀ child childValid leaf, layerPlainProductionCacheRemaining cones child <
      layerPlainProductionCacheRemaining cones cache → first child childValid leaf = second child childValid leaf)
    (key : Nat × Nat × Bool) :
    layerPlainProductionRecordLookupStep cones focus cache valid record first key =
      layerPlainProductionRecordLookupStep cones focus cache valid record second key := by
  dsimp only [layerPlainProductionRecordLookupStep]
  split
  · apply layer_plain_shift_lookup_congr
    intro leaf
    apply same
    exact layer_plain_cache_next_decreases cones focus cache record.val.fst.fst record.val.snd.val
      (fun _ => 0) record.val.fst.snd (layer_plain_cache_record_legal cones focus cache record)
  · apply layer_plain_cache_incoming_congr
    intro summary
    exact layer_plain_class_lookup_smaller_congr cones focus cache valid record.val.fst.fst
      record.val.snd.val record.val.fst.snd (layer_plain_cache_record_legal cones focus cache record)
      summary first second same key

theorem layer_plain_pruned_lookup_smaller_congr [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (first second : LayerPlainProductionLookup focus)
    (same : ∀ child childValid leaf, layerPlainProductionCacheRemaining cones child <
      layerPlainProductionCacheRemaining cones cache → first child childValid leaf = second child childValid leaf)
    (key : Nat × Nat × Bool) :
    layerPlainProductionPrunedLookupStep cones focus cache valid first key =
      layerPlainProductionPrunedLookupStep cones focus cache valid second key := by
  unfold layerPlainProductionPrunedLookupStep
  apply congrArg List.sum
  apply List.map_congr_left
  intro record _
  split
  · exact congrArg (fun value => (Binomial cache.unplacedPhysical record.val.snd.val : Int) * value)
      (layer_plain_record_lookup_smaller_congr cones focus cache valid record first second same key)
  · rfl

theorem layer_plain_zero_remaining_record_impossible [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (empty : layerPlainProductionCacheRemaining cones cache = 0)
    (record : LayerPlainProductionRecord cones focus cache) : False := by
  have smaller := layer_plain_cache_next_decreases cones focus cache record.val.fst.fst record.val.snd.val
    (fun _ => 0) record.val.fst.snd (layer_plain_cache_record_legal cones focus cache record)
  rw [empty] at smaller
  exact Nat.not_lt_zero _ smaller

theorem layer_plain_zero_remaining_records_empty [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (empty : layerPlainProductionCacheRemaining cones cache = 0) :
    (layerPlainProductionRecordListing cones focus cache).elements = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro record _
  exact layer_plain_zero_remaining_record_impossible cones focus cache empty record

theorem layer_plain_zero_remaining_pruned_step [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (empty : layerPlainProductionCacheRemaining cones cache = 0)
    (lookup : LayerPlainProductionLookup focus) (key : Nat × Nat × Bool) :
    layerPlainProductionPrunedLookupStep cones focus cache valid lookup key = 0 := by
  unfold layerPlainProductionPrunedLookupStep
  rw [layer_plain_zero_remaining_records_empty cones focus cache empty]
  rfl

end ReducibleFlow.Formal


