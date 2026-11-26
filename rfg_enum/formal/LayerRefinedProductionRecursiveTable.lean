module
public import LayerRefinedProductionFullOutput

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

/-- Complete executable refined output dictionary. Every recursive
call is on a proved strictly depleted cache. Terminal full histograms,
signed transitions and shifted output keys are canonically coalesced. -/
def layerRefinedProductionRecursiveTable [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache) :
    FiniteWeightedTable LayerRefinedProductionOutputKey :=
  weightedTableCompact
    (layerRefinedProductionZeroTable cones cache ++
      weightedTableBind (layerRefinedProductionCompactChildTable cones focus ownerWidth cache valid)
        (fun child => weightedTablePushforward (layerRefinedProductionOutputShift child.val.snd)
          (layerRefinedProductionRecursiveTable cones focus ownerWidth child.val.fst child.property.1)))
termination_by layerRefinedProductionCacheRemaining cones cache
decreasing_by exact child.property.2

open Classical

/-- Every key and complete histogram of the native decreasing table
equals the full original cache count. No finite-prefix control, fuel,
chosen future, or assumed child correctness occurs in the theorem. -/
theorem layer_refined_production_recursive_table_spec [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableObservation (layerRefinedProductionRecursiveTable cones focus ownerWidth cache valid)
      (layerRefinedProductionOutputTest key histogram) =
      layerRefinedProductionCacheCompleteSpec cones focus acyclic ownerWidth cache key histogram := by
  have all : ∀ n current (currentValid : LayerRefinedProductionCacheValid cones focus ownerWidth current),
      layerRefinedProductionCacheRemaining cones current = n → ∀ leaf full,
        weightedTableObservation (layerRefinedProductionRecursiveTable cones focus ownerWidth current currentValid)
          (layerRefinedProductionOutputTest leaf full) =
        layerRefinedProductionCacheCompleteSpec cones focus acyclic ownerWidth current leaf full := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro current currentValid size leaf full
      refine Eq.trans ?_ (layer_refined_production_complete_numeric_recurrence cones focus acyclic ownerWidth
        current currentValid leaf full).symm
      rw [layerRefinedProductionRecursiveTable, weighted_table_compact_observation,
        weighted_table_observation_append, weighted_table_bind_observation,
        layer_refined_production_zero_table_spec cones focus acyclic ownerWidth current currentValid leaf full]
      apply congrArg (fun total => weightedTableLookup
        (layerRefinedProductionCacheRelativeSpec cones focus acyclic ownerWidth current 0 full) leaf + total)
      unfold layerRefinedProductionLookupStep layerRefinedProductionChildLookup
      apply weighted_table_observation_congr
      intro child
      refine (layer_refined_production_full_output_shift_lookup _ child.val.snd leaf full).trans ?_
      apply layer_plain_shift_lookup_congr
      intro childKey
      exact ih (layerRefinedProductionCacheRemaining cones child.val.fst) (by
        have smaller := child.property.2
        omega) child.val.fst child.property.1 rfl childKey full
  exact all (layerRefinedProductionCacheRemaining cones cache) cache valid rfl key histogram

/-- Full source/loop correctness for any actual represented prefix:
the executable table counts every accepted future and escape histogram. -/
theorem layer_refined_production_actual_recursive_table [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (occupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan value))
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableObservation (layerRefinedProductionRecursiveTable cones plan.focus ownerWidth cache valid)
      (layerRefinedProductionOutputTest key histogram) =
      layerRefinedRelativeEvaluation cones frees plan value key histogram :=
  (layer_refined_production_recursive_table_spec cones plan.focus plan.acyclic ownerWidth cache valid
    key histogram).trans
    (layer_refined_production_actual_complete_spec cones frees plan value idle returns ownerWidth cache valid
      rep occupied key histogram)

def layerRefinedProductionRootTable [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (physical : Nat) (returnPresent : Bool) :
    FiniteWeightedTable LayerRefinedProductionOutputKey :=
  layerRefinedProductionRecursiveTable cones focus
    (layerRefinedProductionCacheRemaining cones (layerRefinedProductionRootCache C physical returnPresent))
    (layerRefinedProductionRootCache C physical returnPresent)
    (layer_refined_production_raw_root_valid cones focus physical returnPresent)

/-- The native root dictionary counts the complete actual zero prefix,
with the optional return excluded from the physical population. -/
theorem layer_refined_production_actual_root_table [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (root : plan.depth = 0) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableObservation
      (layerRefinedProductionRootTable cones plan.focus
        (layerRefinedProductionPhysicalSourceListing frees plan.ret).elements.length plan.ret.isSome)
      (layerRefinedProductionOutputTest key histogram) =
      layerRefinedRelativeEvaluation cones frees plan (layerZeroTrackedValues F) key histogram :=
  layer_refined_production_actual_recursive_table cones frees plan (layerZeroTrackedValues F)
    (fun _ _ => ⟨rfl, rfl⟩) (layer_zero_return_counter_invariant plan) _ _
    (layer_refined_production_raw_root_valid cones plan.focus _ _)
    (layer_refined_production_root_prefix_rep frees plan root)
    (layer_refined_production_prefix_root_occupied frees plan (layerZeroTrackedValues F) root) key histogram

end ReducibleFlow.Formal

