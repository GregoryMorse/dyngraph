module
public import LayerRefinedProductionLookupStep

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

theorem layer_refined_production_prefix_remaining (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache) :
    layerPlacementRemaining (sumListing cones frees) plan.position =
      layerRefinedProductionCacheRemaining cones cache := by
  let labels := layerPlainCountStateLabels frees plan value
  rw [layer_future_remaining_transport cones frees _ labels.val plan _ labels.property.1,
    layer_plain_cache_actual_remaining cones _
      (layer_refined_production_prefix_plain_population_guard frees plan value idle cache rep),
    ← layer_refined_production_prefix_plain_cache frees plan value idle cache rep]
  rfl

theorem layer_refined_production_canonical_remaining [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache) :
    layerPlacementRemaining (sumListing cones (layerRefinedCanonicalSourceListing cache))
      (layerRefinedCanonicalPlan cones focus acyclic cache valid.plain).position =
      layerRefinedProductionCacheRemaining cones cache :=
  layer_refined_production_prefix_remaining cones (layerRefinedCanonicalSourceListing cache)
    (layerRefinedCanonicalPlan cones focus acyclic cache valid.plain) (layerRefinedCanonicalValues cache)
    (layer_refined_canonical_idle cones focus acyclic cache valid.plain) cache
    (layer_refined_canonical_prefix_rep cones focus acyclic ownerWidth cache valid)

theorem layer_refined_production_cache_relative_above_remaining [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (layers : Nat) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat)
    (tooMany : layerRefinedProductionCacheRemaining cones cache < layers) :
    weightedTableLookup
      (layerRefinedProductionCacheRelativeSpec cones focus acyclic ownerWidth cache layers histogram) key = 0 := by
  unfold layerRefinedProductionCacheRelativeSpec
  rw [dite_eq_left valid, layer_refined_relative_output_table_lookup, layer_refined_relative_table_spec]
  apply layer_future_refined_table_above_bound
  rw [layer_refined_production_canonical_remaining cones focus acyclic ownerWidth cache valid]
  exact tooMany

/-- Complete semantic cache count. The cap is the proved number of
unplaced vertices; every future beyond it is impossible. -/
noncomputable def layerRefinedProductionCacheCompleteSpec [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C) (key : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat) : Int :=
  IntPrefixSum (layerRefinedProductionCacheRemaining cones cache + 1)
    (fun layers => weightedTableLookup
      (layerRefinedProductionCacheRelativeSpec cones focus acyclic ownerWidth cache layers histogram) key)

theorem layer_refined_production_actual_complete_spec [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (occupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan value))
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerRefinedProductionCacheCompleteSpec cones plan.focus plan.acyclic ownerWidth cache key histogram =
      layerRefinedRelativeEvaluation cones frees plan value key histogram := by
  unfold layerRefinedProductionCacheCompleteSpec layerRefinedRelativeEvaluation
  rw [layer_refined_production_prefix_remaining cones frees plan value idle cache rep]
  unfold IntPrefixSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro layers _
  exact layer_refined_actual_cache_relative_lookup cones frees plan value idle returns ownerWidth cache
    valid rep occupied layers.val key histogram

theorem layer_refined_production_complete_sufficient_cap [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (cap : Nat) (enough : layerRefinedProductionCacheRemaining cones cache ≤ cap)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    IntPrefixSum (cap + 1) (fun layers => weightedTableLookup
      (layerRefinedProductionCacheRelativeSpec cones focus acyclic ownerWidth cache layers histogram) key) =
      layerRefinedProductionCacheCompleteSpec cones focus acyclic ownerWidth cache key histogram := by
  unfold layerRefinedProductionCacheCompleteSpec
  apply int_prefix_sum_truncate
  · omega
  · intro layers lower _
    exact layer_refined_production_cache_relative_above_remaining cones focus acyclic ownerWidth cache
      valid layers key histogram (by omega)

theorem layer_refined_production_lookup_step_add [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (first second : LayerRefinedProductionLookup cones focus ownerWidth)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerRefinedProductionLookupStep cones focus ownerWidth cache valid
      (fun child childValid leaf full => first child childValid leaf full + second child childValid leaf full)
      key histogram =
    layerRefinedProductionLookupStep cones focus ownerWidth cache valid first key histogram +
      layerRefinedProductionLookupStep cones focus ownerWidth cache valid second key histogram := by
  unfold layerRefinedProductionLookupStep layerRefinedProductionChildLookup weightedTableObservation
  simp only [layer_plain_shift_lookup_add, Int.mul_add, sum_map_add_integer]

theorem layer_refined_production_lookup_step_zero [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerRefinedProductionLookupStep cones focus ownerWidth cache valid (fun _ _ _ _ => 0) key histogram = 0 := by
  unfold layerRefinedProductionLookupStep layerRefinedProductionChildLookup weightedTableObservation
  simp only [layer_plain_shift_lookup_zero, Int.mul_zero, sum_map_zero_integer]

theorem layer_refined_production_lookup_step_prefix [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (lookups : Nat → LayerRefinedProductionLookup cones focus ownerWidth)
    (n : Nat) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerRefinedProductionLookupStep cones focus ownerWidth cache valid
      (fun child childValid leaf full => IntPrefixSum n (fun i => lookups i child childValid leaf full))
      key histogram =
    IntPrefixSum n (fun i => layerRefinedProductionLookupStep cones focus ownerWidth cache valid
      (lookups i) key histogram) := by
  induction n with
  | zero =>
    exact (layer_refined_production_lookup_step_zero cones focus ownerWidth cache valid key histogram).trans
      (int_prefix_sum_zero _).symm
  | succ n ih =>
    have callbacks :
        (fun child childValid leaf full => IntPrefixSum (n + 1) (fun i => lookups i child childValid leaf full)) =
        (fun child childValid leaf full => IntPrefixSum n (fun i => lookups i child childValid leaf full) +
          lookups n child childValid leaf full) := by
      funext child childValid leaf full
      exact int_prefix_sum_succ n _
    rw [callbacks, layer_refined_production_lookup_step_add, ih, int_prefix_sum_succ]

theorem layer_refined_production_empty_lookup_step [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (empty : layerRefinedProductionCacheRemaining cones cache = 0)
    (continuation : LayerRefinedProductionLookup cones focus ownerWidth)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerRefinedProductionLookupStep cones focus ownerWidth cache valid continuation key histogram = 0 := by
  have tableEmpty : layerRefinedProductionCompactChildTable cones focus ownerWidth cache valid = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro entry _
    have smaller := entry.fst.property.2
    omega
  unfold layerRefinedProductionLookupStep
  rw [tableEmpty]
  rfl

/-- The complete original refined count satisfies the numerical
terminal-plus-smaller-children recurrence at every full histogram. -/
theorem layer_refined_production_complete_numeric_recurrence [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerRefinedProductionCacheCompleteSpec cones focus acyclic ownerWidth cache key histogram =
    weightedTableLookup
      (layerRefinedProductionCacheRelativeSpec cones focus acyclic ownerWidth cache 0 histogram) key +
    layerRefinedProductionLookupStep cones focus ownerWidth cache valid
      (fun child _ leaf full => layerRefinedProductionCacheCompleteSpec cones focus acyclic ownerWidth
        child leaf full) key histogram := by
  cases remaining : layerRefinedProductionCacheRemaining cones cache with
  | zero =>
    rw [layer_refined_production_empty_lookup_step cones focus ownerWidth cache valid remaining,
      Int.add_zero]
    unfold layerRefinedProductionCacheCompleteSpec
    rw [remaining, int_prefix_sum_head, int_prefix_sum_zero, Int.add_zero]
  | succ cap =>
    unfold layerRefinedProductionCacheCompleteSpec at ⊢
    rw [remaining, int_prefix_sum_head]
    apply congrArg (fun total => weightedTableLookup
      (layerRefinedProductionCacheRelativeSpec cones focus acyclic ownerWidth cache 0 histogram) key + total)
    calc
      _ = IntPrefixSum (cap + 1) (fun layers => layerRefinedProductionLookupStep cones focus ownerWidth cache valid
          (fun child _ leaf full => weightedTableLookup
            (layerRefinedProductionCacheRelativeSpec cones focus acyclic ownerWidth child layers full) leaf)
          key histogram) := by
        apply int_prefix_sum_congr
        intro layers _
        exact (layer_refined_production_lookup_step_spec cones focus acyclic ownerWidth cache valid
          layers key histogram).symm
      _ = layerRefinedProductionLookupStep cones focus ownerWidth cache valid
          (fun child _ leaf full => IntPrefixSum (cap + 1) (fun layers => weightedTableLookup
            (layerRefinedProductionCacheRelativeSpec cones focus acyclic ownerWidth child layers full) leaf))
          key histogram := (layer_refined_production_lookup_step_prefix cones focus ownerWidth cache valid _
            (cap + 1) key histogram).symm
      _ = _ := by
        apply layer_refined_production_lookup_step_smaller_congr
        intro child childValid smaller leaf full
        apply layer_refined_production_complete_sufficient_cap cones focus acyclic ownerWidth child
          childValid cap
        rw [remaining] at smaller
        omega

end ReducibleFlow.Formal

