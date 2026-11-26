module
public import LayerPlainProductionIncomingTable
public import LayerPlainProductionCacheKey

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

def layerPlainProductionInitialChild (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn) :
    LayerPlainProductionDescendingChild cones focus cache :=
  ⟨layerPlainProductionInitialTransition cones cache chosen fresh pickedReturn,
    layer_plain_cache_next_valid focus cache valid chosen fresh (fun _ => 0) pickedReturn legal,
    layer_plain_cache_next_decreases cones focus cache chosen fresh (fun _ => 0) pickedReturn legal⟩

def layerPlainProductionClassChild (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn)
    (summary : LayerPlainRegimeSummary) (outcome : LayerPlainProductionClassKey) :
    LayerPlainProductionDescendingChild cones focus cache :=
  ⟨layerPlainProductionClassTransition cache chosen fresh pickedReturn summary outcome,
    layer_plain_class_transition_valid focus cache valid chosen fresh pickedReturn legal summary outcome,
    layer_plain_cache_next_decreases cones focus cache chosen fresh
      (fun positive => layerPlainProductionClassLookup outcome.fst positive) pickedReturn legal⟩

def layerPlainProductionChildObservation (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (lookup : LayerPlainProductionLookup focus) (key : Nat × Nat × Bool)
    (child : LayerPlainProductionDescendingChild cones focus cache) : Int :=
  layerPlainProductionShiftLookup child.val.snd key (lookup child.val.fst child.property.1)

def layerPlainProductionClassChildTable (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn)
    (summary : LayerPlainRegimeSummary) :
    FiniteWeightedTable (LayerPlainProductionDescendingChild cones focus cache) :=
  weightedTablePushforward
    (layerPlainProductionClassChild cones focus cache valid chosen fresh pickedReturn legal summary)
    (layerPlainProductionBothCacheTable cache summary)

theorem layer_plain_class_child_table_observation [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn)
    (summary : LayerPlainRegimeSummary) (lookup : LayerPlainProductionLookup focus) (key : Nat × Nat × Bool) :
    weightedTableObservation
      (layerPlainProductionClassChildTable cones focus cache valid chosen fresh pickedReturn legal summary)
      (layerPlainProductionChildObservation cones focus cache lookup key) =
      layerPlainProductionClassLookupStep cones focus cache valid chosen fresh pickedReturn legal summary lookup key := by
  unfold layerPlainProductionClassChildTable
  rw [weighted_table_pushforward_observation]
  rfl

def layerPlainProductionRecordChildTable [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (record : LayerPlainProductionRecord cones focus cache) :
    FiniteWeightedTable (LayerPlainProductionDescendingChild cones focus cache) :=
  let chosen := record.val.fst.fst
  let fresh := record.val.snd.val
  let pickedReturn := record.val.fst.snd
  let legal := layer_plain_cache_record_legal cones focus cache record
  if layerPlainProductionCacheFirstCheck cones cache = true then
    [(layerPlainProductionInitialChild cones focus cache valid chosen fresh pickedReturn legal, 1)]
  else weightedTableBind
    (layerPlainProductionIncomingTable cones focus cache chosen fresh pickedReturn)
    (layerPlainProductionClassChildTable cones focus cache valid chosen fresh pickedReturn legal)

theorem layer_plain_record_child_table_observation [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (record : LayerPlainProductionRecord cones focus cache)
    (lookup : LayerPlainProductionLookup focus) (key : Nat × Nat × Bool) :
    weightedTableObservation (layerPlainProductionRecordChildTable cones focus cache valid record)
      (layerPlainProductionChildObservation cones focus cache lookup key) =
      layerPlainProductionRecordLookupStep cones focus cache valid record lookup key := by
  dsimp only [layerPlainProductionRecordChildTable, layerPlainProductionRecordLookupStep]
  by_cases first : layerPlainProductionCacheFirstCheck cones cache = true
  · rw [if_pos first, if_pos first]
    simp only [weightedTableObservation, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Int.one_mul, Int.add_zero]
    rfl
  · rw [if_neg first, if_neg first, weighted_table_bind_observation,
      layer_plain_incoming_table_observation]
    apply layer_plain_cache_incoming_congr
    intro summary
    exact layer_plain_class_child_table_observation cones focus cache valid record.val.fst.fst
      record.val.snd.val record.val.fst.snd (layer_plain_cache_record_legal cones focus cache record) summary lookup key

end ReducibleFlow.Formal


