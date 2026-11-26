module
public import LayerRefinedProductionUnfedRecord

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {K : Type w}

theorem layer_plain_shift_lookup_prefix_sum (offset key : Nat × Nat × Bool)
    (lookups : Nat → (Nat × Nat × Bool) → Int) (n : Nat) :
    layerPlainProductionShiftLookup offset key (fun leaf => IntPrefixSum n (fun i => lookups i leaf)) =
      IntPrefixSum n (fun i => layerPlainProductionShiftLookup offset key (lookups i)) := by
  induction n with
  | zero => exact (layer_plain_shift_lookup_zero offset key).trans (int_prefix_sum_zero _).symm
  | succ n ih =>
    have callbacks : (fun leaf => IntPrefixSum (n + 1) (fun i => lookups i leaf)) =
        (fun leaf => IntPrefixSum n (fun i => lookups i leaf) + lookups n leaf) := by
      funext leaf
      exact int_prefix_sum_succ n _
    rw [callbacks, layer_plain_shift_lookup_add, ih, int_prefix_sum_succ]

theorem weighted_table_observation_prefix_sum (table : FiniteWeightedTable K)
    (observe : Nat → K → Int) (n : Nat) :
    weightedTableObservation table (fun key => IntPrefixSum n (fun i => observe i key)) =
      IntPrefixSum n (fun i => weightedTableObservation table (observe i)) := by
  induction n with
  | zero =>
    simp only [int_prefix_sum_zero, weightedTableObservation, Int.mul_zero, sum_map_zero_integer]
  | succ n ih =>
    simp only [int_prefix_sum_succ]
    unfold weightedTableObservation at ⊢ ih
    simp only [Int.mul_add, sum_map_add_integer]
    rw [ih]

/-- A full native child continuation is exactly the sum of all its
layer continuations through the parent's sufficient placement cap. -/
theorem layer_refined_production_recursive_child_prefix [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (ownerWidth : Nat)
    (parent : LayerRefinedProductionCacheData C)
    (child : LayerRefinedProductionDescendingChild cones focus ownerWidth parent)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerRefinedProductionRecursiveChildObservation cones focus ownerWidth parent key histogram child =
    IntPrefixSum (layerRefinedProductionCacheRemaining cones parent + 1)
      (fun layers => layerRefinedProductionRelativeChildDataLookup cones focus acyclic ownerWidth
        layers key histogram child.val) := by
  unfold layerRefinedProductionRecursiveChildObservation
  calc
    _ = layerPlainProductionShiftLookup child.val.snd key (fun leaf =>
        IntPrefixSum (layerRefinedProductionCacheRemaining cones parent + 1) (fun layers =>
          weightedTableLookup (layerRefinedProductionCacheRelativeSpec cones focus acyclic ownerWidth
            child.val.fst layers histogram) leaf)) := by
      apply layer_plain_shift_lookup_congr
      intro leaf
      exact (layer_refined_production_recursive_table_spec cones focus acyclic ownerWidth child.val.fst
        child.property.1 leaf histogram).trans
        (layer_refined_production_complete_sufficient_cap cones focus acyclic ownerWidth child.val.fst
          child.property.1 (layerRefinedProductionCacheRemaining cones parent)
          (Nat.le_of_lt child.property.2) leaf histogram).symm
    _ = IntPrefixSum (layerRefinedProductionCacheRemaining cones parent + 1) (fun layers =>
        layerPlainProductionShiftLookup child.val.snd key (fun leaf =>
          weightedTableLookup (layerRefinedProductionCacheRelativeSpec cones focus acyclic ownerWidth
            child.val.fst layers histogram) leaf)) := layer_plain_shift_lookup_prefix_sum _ _ _ _
    _ = _ := by
      apply int_prefix_sum_congr
      intro layers _
      exact (layer_refined_production_relative_child_inverse_lookup cones focus acyclic ownerWidth
        child.val layers key histogram).symm

/-- Rejected record dictionaries contribute zero even when their
children use the complete proved native recursive tables. -/
theorem layer_refined_production_rejected_record_complete_zero [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (record : LayerPlainProductionRecord cones focus (layerRefinedProductionCachePlain cache))
    (rejected : layerPlainProductionFedRecordCheck cones focus (layerRefinedProductionCachePlain cache)
      record.val ≠ true)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableObservation (layerRefinedProductionRecordChildTable cones focus ownerWidth cache valid record)
      (layerRefinedProductionRecursiveChildObservation cones focus ownerWidth cache key histogram) = 0 := by
  calc
    _ = weightedTableObservation
        (layerRefinedProductionRecordChildTable cones focus ownerWidth cache valid record)
        (fun child => IntPrefixSum (layerRefinedProductionCacheRemaining cones cache + 1)
          (fun layers => layerRefinedProductionRelativeChildDataLookup cones focus acyclic ownerWidth
            layers key histogram child.val)) := by
      apply weighted_table_observation_congr
      intro child
      exact layer_refined_production_recursive_child_prefix cones focus acyclic ownerWidth cache child key histogram
    _ = IntPrefixSum (layerRefinedProductionCacheRemaining cones cache + 1) (fun layers =>
        weightedTableObservation (layerRefinedProductionRecordChildTable cones focus ownerWidth cache valid record)
          (fun child => layerRefinedProductionRelativeChildDataLookup cones focus acyclic ownerWidth
            layers key histogram child.val)) := weighted_table_observation_prefix_sum _ _ _
    _ = _ := by
      have zeroEach : (fun layers => weightedTableObservation
          (layerRefinedProductionRecordChildTable cones focus ownerWidth cache valid record)
          (fun child => layerRefinedProductionRelativeChildDataLookup cones focus acyclic ownerWidth
            layers key histogram child.val)) = fun _ => 0 := by
        funext layers
        exact layer_refined_production_rejected_record_layer_zero cones focus acyclic ownerWidth cache valid
          record rejected layers key histogram
      rw [zeroEach]
      exact sum_map_zero_integer _

end ReducibleFlow.Formal

