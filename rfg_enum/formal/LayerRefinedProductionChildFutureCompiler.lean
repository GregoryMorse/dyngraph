module
public import LayerRefinedProductionChildKeyObservation
public import LayerRefinedProductionRawChildState
public import LayerRefinedProductionCanonicalFutures

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

/-- Semantic continuation on a concrete numerical child key. The child
plan is constructed from count words; validity is established for every
key emitted by a legal transition before this callback is evaluated. -/
noncomputable def layerRefinedProductionCanonicalChildFuture [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b))
    (ownerWidth : Nat) (parent : LayerRefinedProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (childKey : LayerRefinedProductionClassKey) (layers : Nat)
    (query : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : Int :=
  let child := layerRefinedProductionCacheNext parent chosen fresh childKey.fst pickedReturn
  if valid : LayerRefinedProductionCacheValid cones focus ownerWidth child then
    layerFutureRefinedTable cones (layerRefinedCanonicalSourceListing child) layers
      (layerRefinedCanonicalPlan cones focus acyclic child valid.plain)
      (layerRelativeRefinedValue (layerRefinedCanonicalValues child)) query histogram
  else 0

/-- Every literal raw child has exactly the future of its constructed
count-word child cache, at each relative key and full output histogram. -/
theorem layer_refined_production_raw_child_canonical_future [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn)
    (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes)
    (layers : Nat) (query : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected)
      (layerRelativeRefinedValue
        (layerRawTrackedNext cones frees plan selected
          (layerCurrentRowsConfiguration plan selected regimes enabled rows) value))
      query histogram =
    layerRefinedProductionCanonicalChildFuture cones plan.focus plan.acyclic ownerWidth cache
      chosen fresh pickedReturn
      (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled value
        ownerWidth cache chosen fresh pickedReturn rows) layers query histogram := by
  have state := layer_refined_production_raw_child_complete_state cones frees plan selected regimes
    enabled value idle returns ownerWidth cache valid rep chosen fresh pickedReturn keyMatch rows
  unfold layerRefinedProductionCanonicalChildFuture
  rw [dite_eq_left state.2.2.2.1]
  exact layer_refined_actual_canonical_cache_future cones frees
    (layerSelectionSuccessor plan selected)
    (layerRawTrackedNext cones frees plan selected
      (layerCurrentRowsConfiguration plan selected regimes enabled rows) value)
    state.2.1 ownerWidth
    (layerRefinedProductionCacheNext cache chosen fresh
      (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled value
        ownerWidth cache chosen fresh pickedReturn rows).fst pickedReturn)
    state.2.2.2.1 state.1 state.2.2.2.2.1 state.2.2.1 layers query histogram

/-- The entire literal source-row future sum is the concrete class-table
observation at graph-free child continuations, for every relative key and
histogram. This is the noninitial outgoing compiler within one regime. -/
theorem layer_refined_production_raw_child_future_compiler [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn)
    (layers : Nat) (query : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
      (LayerNextProfiles plan selected.val) regimes).elements.map (fun rows =>
        layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected)
          (layerRelativeRefinedValue
            (layerRawTrackedNext cones frees plan selected
              (layerCurrentRowsConfiguration plan selected regimes enabled rows) value))
          query histogram)).sum =
    weightedTableObservation
      (layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
        (layerPlainRegimeSummary cones frees plan selected regimes).previousTargets
        (layerPlainRegimeSummary cones frees plan selected regimes).olderTargets
        (layerPlainRegimeSummary cones frees plan selected regimes).previousReturn
        (layerPlainRegimeSummary cones frees plan selected regimes).olderReturn)
      (fun childKey => layerRefinedProductionCanonicalChildFuture cones plan.focus plan.acyclic
        ownerWidth cache chosen fresh pickedReturn childKey layers query histogram) := by
  have rowsEqual :
      ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
        (LayerNextProfiles plan selected.val) regimes).elements.map (fun rows =>
          layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected)
            (layerRelativeRefinedValue
              (layerRawTrackedNext cones frees plan selected
                (layerCurrentRowsConfiguration plan selected regimes enabled rows) value))
            query histogram)).sum =
      ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
        (LayerNextProfiles plan selected.val) regimes).elements.map (fun rows =>
          layerRefinedProductionCanonicalChildFuture cones plan.focus plan.acyclic ownerWidth cache
            chosen fresh pickedReturn
            (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled value
              ownerWidth cache chosen fresh pickedReturn rows) layers query histogram)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro rows _
    exact layer_refined_production_raw_child_canonical_future cones frees plan selected regimes
      enabled value idle returns ownerWidth cache valid rep chosen fresh pickedReturn keyMatch
      rows layers query histogram
  rw [rowsEqual]
  have unsigned := layer_refined_production_raw_child_key_observation cones frees plan selected
    regimes enabled value idle returns ownerWidth cache valid rep chosen fresh pickedReturn
    keyMatch (fun childKey =>
      layerRefinedProductionCanonicalChildFuture cones plan.focus plan.acyclic ownerWidth cache
        chosen fresh pickedReturn childKey layers query histogram)
  obtain ⟨previousTargets, olderTargets⟩ :=
    layer_refined_production_cohort_summary_targets cones frees plan selected regimes
  obtain ⟨previousReturn, olderReturn⟩ :=
    layer_refined_production_cohort_summary_return cones frees plan selected regimes
  rw [previousTargets, olderTargets, previousReturn, olderReturn] at unsigned
  exact unsigned

end ReducibleFlow.Formal

