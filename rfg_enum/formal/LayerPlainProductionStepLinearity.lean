module
public import LayerPlainProductionPrunedLookup

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

theorem layer_plain_cache_incoming_add [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (first second : LayerPlainRegimeSummary → Int) :
    layerPlainProductionCacheIncoming cones focus cache chosen fresh pickedReturn
      (fun summary => first summary + second summary) =
      layerPlainProductionCacheIncoming cones focus cache chosen fresh pickedReturn first +
      layerPlainProductionCacheIncoming cones focus cache chosen fresh pickedReturn second := by
  unfold layerPlainProductionCacheIncoming layerNumericPacketTransition weightedTableObservation
  simp only [Int.mul_add, sum_map_add_integer]

theorem layer_plain_cache_incoming_zero [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) :
    layerPlainProductionCacheIncoming cones focus cache chosen fresh pickedReturn (fun _ => 0) = 0 := by
  unfold layerPlainProductionCacheIncoming layerNumericPacketTransition weightedTableObservation
  simp only [Int.mul_zero, sum_map_zero_integer]

theorem layer_plain_class_lookup_step_add [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn)
    (summary : LayerPlainRegimeSummary) (first second : LayerPlainProductionLookup focus)
    (key : Nat × Nat × Bool) :
    layerPlainProductionClassLookupStep cones focus cache valid chosen fresh pickedReturn legal summary
      (fun child childValid leaf => first child childValid leaf + second child childValid leaf) key =
      layerPlainProductionClassLookupStep cones focus cache valid chosen fresh pickedReturn legal summary first key +
      layerPlainProductionClassLookupStep cones focus cache valid chosen fresh pickedReturn legal summary second key := by
  unfold layerPlainProductionClassLookupStep weightedTableObservation
  simp only [layer_plain_shift_lookup_add, Int.mul_add, sum_map_add_integer]

theorem layer_plain_class_lookup_step_zero [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn)
    (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool) :
    layerPlainProductionClassLookupStep cones focus cache valid chosen fresh pickedReturn legal summary
      (fun _ _ _ => 0) key = 0 := by
  unfold layerPlainProductionClassLookupStep weightedTableObservation
  simp only [layer_plain_shift_lookup_zero, Int.mul_zero, sum_map_zero_integer]

theorem layer_plain_record_lookup_step_add [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (record : LayerPlainProductionRecord cones focus cache) (first second : LayerPlainProductionLookup focus)
    (key : Nat × Nat × Bool) :
    layerPlainProductionRecordLookupStep cones focus cache valid record
      (fun child childValid leaf => first child childValid leaf + second child childValid leaf) key =
      layerPlainProductionRecordLookupStep cones focus cache valid record first key +
      layerPlainProductionRecordLookupStep cones focus cache valid record second key := by
  dsimp only [layerPlainProductionRecordLookupStep]
  split
  · exact layer_plain_shift_lookup_add _ _ _ _
  · simp only [layer_plain_class_lookup_step_add, layer_plain_cache_incoming_add]

theorem layer_plain_record_lookup_step_zero [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (record : LayerPlainProductionRecord cones focus cache) (key : Nat × Nat × Bool) :
    layerPlainProductionRecordLookupStep cones focus cache valid record (fun _ _ _ => 0) key = 0 := by
  dsimp only [layerPlainProductionRecordLookupStep]
  split
  · exact layer_plain_shift_lookup_zero _ _
  · simp only [layer_plain_class_lookup_step_zero, layer_plain_cache_incoming_zero]

theorem layer_plain_pruned_lookup_step_add [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (first second : LayerPlainProductionLookup focus)
    (key : Nat × Nat × Bool) :
    layerPlainProductionPrunedLookupStep cones focus cache valid
      (fun child childValid leaf => first child childValid leaf + second child childValid leaf) key =
      layerPlainProductionPrunedLookupStep cones focus cache valid first key +
      layerPlainProductionPrunedLookupStep cones focus cache valid second key := by
  unfold layerPlainProductionPrunedLookupStep
  rw [← sum_map_add_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro record _
  split
  · rw [layer_plain_record_lookup_step_add, Int.mul_add]
  · exact (Int.zero_add 0).symm

theorem layer_plain_pruned_lookup_step_zero [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (key : Nat × Nat × Bool) :
    layerPlainProductionPrunedLookupStep cones focus cache valid (fun _ _ _ => 0) key = 0 := by
  unfold layerPlainProductionPrunedLookupStep
  simp only [layer_plain_record_lookup_step_zero, Int.mul_zero, ite_self, sum_map_zero_integer]

/-- Interchange the finite length sum and the signed numeric step.
This includes all binomial, technology-packet and physical-class sums. -/
theorem layer_plain_pruned_lookup_step_prefix [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (lookups : Nat → LayerPlainProductionLookup focus) (n : Nat) (key : Nat × Nat × Bool) :
    layerPlainProductionPrunedLookupStep cones focus cache valid
      (fun child childValid leaf => IntPrefixSum n (fun i => lookups i child childValid leaf)) key =
      IntPrefixSum n (fun i => layerPlainProductionPrunedLookupStep cones focus cache valid (lookups i) key) := by
  induction n with
  | zero =>
    exact (layer_plain_pruned_lookup_step_zero cones focus cache valid key).trans
      (int_prefix_sum_zero _).symm
  | succ n ih =>
    have callbacks : (fun child childValid leaf => IntPrefixSum (n + 1) (fun i => lookups i child childValid leaf)) =
        (fun child childValid leaf => IntPrefixSum n (fun i => lookups i child childValid leaf) + lookups n child childValid leaf) := by
      funext child childValid leaf
      exact int_prefix_sum_succ n _
    rw [callbacks, layer_plain_pruned_lookup_step_add, ih, int_prefix_sum_succ]

end ReducibleFlow.Formal


