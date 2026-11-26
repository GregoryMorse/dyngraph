module
public import LayerRefinedProductionChildFutureCompiler
public import LayerPlainOutputTables
public import LayerRegimeBranchMatrices
public import LayerGlobalRegimeHistogram

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F G : Type}

open Classical

/-- One accepted refined future's key and full-histogram weight. -/
noncomputable def layerFutureRefinedOutput (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (histogram : (Nat × Bool) → Nat)
    (path : LayerFuturePath plan layers) : (Nat × Nat × Bool) × Int :=
  let finalValue := layerFutureAccumulate cones frees layers plan value path
  (layerTrackedPlainKey frees finalValue,
    layerTrackedRefinedTerminalWeight frees finalValue histogram)

/-- Exact finite output table at a fixed full physical histogram.
It enumerates accepted semantic future paths and is used to certify
the key shift before replacing the continuation by the recursive DP. -/
noncomputable def layerFutureRefinedOutputTable (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (histogram : (Nat × Bool) → Nat) :
    FiniteWeightedTable (Nat × Nat × Bool) :=
  (layerFuturePathListing cones frees plan layers).elements.map
    (layerFutureRefinedOutput cones frees layers plan value histogram)

/-- Lookup in the finite refined output table is the original all-orders
keyed future count, for the complete histogram rather than a marginal. -/
theorem layer_future_refined_output_lookup (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (key : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat) :
    weightedTableLookup (layerFutureRefinedOutputTable cones frees layers plan value histogram) key =
      layerFutureRefinedTable cones frees layers plan value key histogram := by
  unfold weightedTableLookup weightedTableObservation layerFutureRefinedOutputTable
    layerFutureRefinedTable
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro path _
  change layerTrackedRefinedTerminalWeight frees
      (layerFutureAccumulate cones frees layers plan value path) histogram *
      (if layerTrackedPlainKey frees
        (layerFutureAccumulate cones frees layers plan value path) = key then 1 else 0) =
    layerFutureRefinedPathWeight cones frees layers plan value key histogram path
  unfold layerFutureRefinedPathWeight
  by_cases same : layerTrackedPlainKey frees
      (layerFutureAccumulate cones frees layers plan value path) = key <;> simp [same]

/-- Refinement keeps old degree and shot flags, so restoring a prefix
changes only the direct count and return-direct Boolean flag. -/
theorem layer_future_refined_output_relative (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (histogram : (Nat × Bool) → Nat)
    (path : LayerFuturePath plan layers) :
    layerFutureRefinedOutput cones frees layers plan value histogram path =
      (layerPlainKeyShift
        (value.direct, 0, layerDegreePositiveBit value.returnDirect)
        (layerFutureRefinedOutput cones frees layers plan
          (layerRelativeRefinedValue value) histogram path).fst,
        (layerFutureRefinedOutput cones frees layers plan
          (layerRelativeRefinedValue value) histogram path).snd) := by
  unfold layerFutureRefinedOutput
  dsimp only
  apply Prod.ext
  · exact layer_future_relative_refined_key cones frees layers plan value path
  · exact layer_future_relative_refined_terminal_weight cones frees layers plan value path histogram

theorem layer_future_refined_output_table_relative (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedOutputTable cones frees layers plan value histogram =
      weightedTablePushforward
        (layerPlainKeyShift (value.direct, 0, layerDegreePositiveBit value.returnDirect))
        (layerFutureRefinedOutputTable cones frees layers plan
          (layerRelativeRefinedValue value) histogram) := by
  unfold layerFutureRefinedOutputTable weightedTablePushforward
  rw [List.map_map]
  apply List.map_congr_left
  intro path _
  exact layer_future_refined_output_relative cones frees layers plan value histogram path

/-- Coalescing a complete relative refined child table before shifting
preserves every absolute keyed count, even when Boolean OR merges keys. -/
theorem layer_future_refined_relative_compact_shift (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (key : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedTable cones frees layers plan value key histogram =
      weightedTableLookup
        (weightedTableCompact
          (weightedTablePushforward
            (layerPlainKeyShift (value.direct, 0, layerDegreePositiveBit value.returnDirect))
            (weightedTableCompact
              (layerFutureRefinedOutputTable cones frees layers plan
                (layerRelativeRefinedValue value) histogram)))) key := by
  rw [weighted_table_compact_pushforward_compact_lookup,
    weighted_table_compact_lookup, ← layer_future_refined_output_table_relative]
  exact (layer_future_refined_output_lookup cones frees layers plan value key histogram).symm

/-- A relative production query is a lookup in the same finite table
with the already-stored shot total restored once, without erasing flags. -/
theorem layer_refined_relative_output_lookup (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (key : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat) :
    layerRefinedRelativeTable cones frees layers plan value key histogram =
      weightedTableLookup
        (layerFutureRefinedOutputTable cones frees layers plan
          (layerRelativeRefinedValue value) histogram)
        (layerRefinedRelativeQuery (layerTrackedReturnIndegree frees value) key) := by
  rw [layer_refined_relative_table_spec]
  exact (layer_future_refined_output_lookup cones frees layers plan
    (layerRelativeRefinedValue value) _ histogram).symm

/-- The actual future-path relabeling transports every observation of
the complete refined output key, including observations that merge
return-direct Boolean flags. -/
theorem layer_relevant_refined_output_observation (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (labels : LabelIso F G) (layers : Nat)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerTrackedValuesMatch labels firstValue secondValue)
    (histogram : (Nat × Bool) → Nat) (observe : (Nat × Nat × Bool) → Int) :
    weightedTableObservation
      (layerFutureRefinedOutputTable cones firstFrees layers first firstValue histogram) observe =
    weightedTableObservation
      (layerFutureRefinedOutputTable cones secondFrees layers second secondValue histogram) observe := by
  unfold weightedTableObservation layerFutureRefinedOutputTable
  rw [List.map_map, List.map_map]
  apply weighted_sum_relabel_integer _ _
    (layerRelevantFuturePathLabels labels layers first second same)
  intro path
  have finalSame := layer_relevant_tracked_future_accumulation cones firstFrees secondFrees labels
    layers first second same firstValue secondValue values path
  have output :
      layerFutureRefinedOutput cones firstFrees layers first firstValue histogram path =
      layerFutureRefinedOutput cones secondFrees layers second secondValue histogram
        ((layerRelevantFuturePathLabels labels layers first second same).forward path) := by
    apply Prod.ext
    · exact layer_tracked_plain_key_transport firstFrees secondFrees labels _ _ finalSame
    · exact layer_tracked_refined_terminal_weight_transport firstFrees secondFrees labels _ _
        finalSame histogram
  exact congrArg (fun entry : (Nat × Nat × Bool) × Int => entry.snd * observe entry.fst) output

/-- Equal represented refined caches have equal finite child-output
observations after direct normalization, not merely equal singleton lookups. -/
theorem layer_refined_production_cache_output_observation (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (firstIdle : LayerIdleSourceCounterInvariant first firstValue)
    (secondIdle : LayerIdleSourceCounterInvariant second secondValue)
    (cache : LayerRefinedProductionCacheData C)
    (firstRep : LayerRefinedProductionPrefixRep firstFrees first firstValue cache)
    (secondRep : LayerRefinedProductionPrefixRep secondFrees second secondValue cache)
    (firstOccupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan firstFrees first firstValue))
    (secondOccupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan secondFrees second secondValue))
    (firstReturns : LayerReturnCounterInvariant first firstValue)
    (secondReturns : LayerReturnCounterInvariant second secondValue)
    (focus : ∀ cone, second.focus cone = first.focus cone)
    (layers : Nat) (histogram : (Nat × Bool) → Nat)
    (observe : (Nat × Nat × Bool) → Int) :
    weightedTableObservation
      (layerFutureRefinedOutputTable cones firstFrees layers first
        (layerRelativeRefinedValue firstValue) histogram) observe =
    weightedTableObservation
      (layerFutureRefinedOutputTable cones secondFrees layers second
        (layerRelativeRefinedValue secondValue) histogram) observe := by
  let labels := layerRefinedProductionPrefixLabels firstFrees secondFrees first second
    firstValue secondValue firstIdle secondIdle cache firstRep secondRep
    firstOccupied secondOccupied firstReturns secondReturns focus
  exact layer_relevant_refined_output_observation cones firstFrees secondFrees labels.val
    layers first second labels.property.1 _ _ labels.property.2 histogram observe

/-- Finite semantic output table for a concrete child cache. Invalid
keys contribute no table entries; legal emitted keys are proved valid. -/
noncomputable def layerRefinedProductionCanonicalChildOutputTable [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b))
    (ownerWidth : Nat) (parent : LayerRefinedProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (childKey : LayerRefinedProductionClassKey) (layers : Nat)
    (histogram : (Nat × Bool) → Nat) : FiniteWeightedTable (Nat × Nat × Bool) :=
  let child := layerRefinedProductionCacheNext parent chosen fresh childKey.fst pickedReturn
  if valid : LayerRefinedProductionCacheValid cones focus ownerWidth child then
    layerFutureRefinedOutputTable cones (layerRefinedCanonicalSourceListing child) layers
      (layerRefinedCanonicalPlan cones focus acyclic child valid.plain)
      (layerRelativeRefinedValue (layerRefinedCanonicalValues child)) histogram
  else []

theorem layer_refined_production_canonical_child_output_lookup [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b))
    (ownerWidth : Nat) (parent : LayerRefinedProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (childKey : LayerRefinedProductionClassKey) (layers : Nat)
    (query : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableLookup
      (layerRefinedProductionCanonicalChildOutputTable cones focus acyclic ownerWidth parent
        chosen fresh pickedReturn childKey layers histogram) query =
      layerRefinedProductionCanonicalChildFuture cones focus acyclic ownerWidth parent
        chosen fresh pickedReturn childKey layers query histogram := by
  unfold layerRefinedProductionCanonicalChildOutputTable
    layerRefinedProductionCanonicalChildFuture
  dsimp only
  by_cases valid : LayerRefinedProductionCacheValid cones focus ownerWidth
      (layerRefinedProductionCacheNext parent chosen fresh childKey.fst pickedReturn)
  · simp only [dite_eq_left valid]
    exact layer_future_refined_output_lookup _ _ _ _ _ _ _
  · simp only [dite_eq_right valid]
    rfl

/-- The finite output table of a literal raw child and its concrete
count-word cache agree under every key observation. This includes the
full distribution needed when a Boolean output shift merges keys. -/
theorem layer_refined_production_raw_child_output_observation [DecidableEq C]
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
    (layers : Nat) (histogram : (Nat × Bool) → Nat)
    (observe : (Nat × Nat × Bool) → Int) :
    weightedTableObservation
      (layerFutureRefinedOutputTable cones frees layers (layerSelectionSuccessor plan selected)
        (layerRelativeRefinedValue
          (layerRawTrackedNext cones frees plan selected
            (layerCurrentRowsConfiguration plan selected regimes enabled rows) value))
        histogram) observe =
    weightedTableObservation
      (layerRefinedProductionCanonicalChildOutputTable cones plan.focus plan.acyclic ownerWidth
        cache chosen fresh pickedReturn
        (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled value
          ownerWidth cache chosen fresh pickedReturn rows) layers histogram) observe := by
  have state := layer_refined_production_raw_child_complete_state cones frees plan selected regimes
    enabled value idle returns ownerWidth cache valid rep chosen fresh pickedReturn keyMatch rows
  let child := layerRefinedProductionCacheNext cache chosen fresh
    (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled value
      ownerWidth cache chosen fresh pickedReturn rows).fst pickedReturn
  change _ = weightedTableObservation
    (if childValid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth child then
      layerFutureRefinedOutputTable cones (layerRefinedCanonicalSourceListing child) layers
        (layerRefinedCanonicalPlan cones plan.focus plan.acyclic child childValid.plain)
        (layerRelativeRefinedValue (layerRefinedCanonicalValues child)) histogram
    else []) observe
  rw [dite_eq_left state.2.2.2.1]
  exact layer_refined_production_cache_output_observation cones frees
    (layerRefinedCanonicalSourceListing child)
    (layerSelectionSuccessor plan selected)
    (layerRefinedCanonicalPlan cones plan.focus plan.acyclic child state.2.2.2.1.plain)
    (layerRawTrackedNext cones frees plan selected
      (layerCurrentRowsConfiguration plan selected regimes enabled rows) value)
    (layerRefinedCanonicalValues child) state.2.1
    (layer_refined_canonical_idle cones plan.focus plan.acyclic child state.2.2.2.1.plain)
    child state.1
    (layer_refined_canonical_prefix_rep cones plan.focus plan.acyclic ownerWidth child
      state.2.2.2.1)
    state.2.2.2.2.1
    (layer_refined_canonical_occupied cones plan.focus plan.acyclic ownerWidth child
      state.2.2.2.1)
    state.2.2.1
    (layer_refined_canonical_return_invariant cones plan.focus plan.acyclic ownerWidth child
      state.2.2.2.1)
    (fun _ => rfl) layers histogram observe

/-- The absolute keyed future of every literal raw branch is a finite
shift of its count-word child output table. Its shift is independent of
the chosen source row; both root counters come from the incoming summary. -/
theorem layer_refined_production_raw_child_absolute_output [DecidableEq C]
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
    (layers : Nat) (absolute : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected)
      (layerRawTrackedNext cones frees plan selected
        (layerCurrentRowsConfiguration plan selected regimes enabled rows) value)
      absolute histogram =
    weightedTableLookup
      (weightedTableCompact
        (weightedTablePushforward
          (layerPlainKeyShift
            (value.direct + (layerPlainRegimeSummary cones frees plan selected regimes).direct,
              0, layerDegreePositiveBit
                (value.returnDirect +
                  (layerPlainRegimeSummary cones frees plan selected regimes).returnDirect)))
          (weightedTableCompact
            (layerRefinedProductionCanonicalChildOutputTable cones plan.focus plan.acyclic
              ownerWidth cache chosen fresh pickedReturn
              (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled value
                ownerWidth cache chosen fresh pickedReturn rows) layers histogram)))) absolute := by
  let next := layerRawTrackedNext cones frees plan selected
    (layerCurrentRowsConfiguration plan selected regimes enabled rows) value
  let output := layerRefinedProductionCanonicalChildOutputTable cones plan.focus plan.acyclic
    ownerWidth cache chosen fresh pickedReturn
    (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled value
      ownerWidth cache chosen fresh pickedReturn rows) layers histogram
  let offset :=
    (value.direct + (layerPlainRegimeSummary cones frees plan selected regimes).direct,
      0, layerDegreePositiveBit
        (value.returnDirect +
          (layerPlainRegimeSummary cones frees plan selected regimes).returnDirect))
  have counters := layer_refined_production_raw_summary_counters cones frees plan selected
    regimes enabled value rows
  have shifted := layer_future_refined_relative_compact_shift cones frees layers
    (layerSelectionSuccessor plan selected) next absolute histogram
  have offsetMatch :
      (next.direct, 0, layerDegreePositiveBit next.returnDirect) = offset := by
    rw [counters.1, counters.2]
  rw [offsetMatch] at shifted
  have transported :
      weightedTableLookup
        (weightedTableCompact
          (weightedTablePushforward (layerPlainKeyShift offset)
            (weightedTableCompact
              (layerFutureRefinedOutputTable cones frees layers
                (layerSelectionSuccessor plan selected) (layerRelativeRefinedValue next)
                histogram)))) absolute =
      weightedTableLookup
        (weightedTableCompact
          (weightedTablePushforward (layerPlainKeyShift offset)
            (weightedTableCompact output))) absolute := by
    rw [weighted_table_compact_pushforward_compact_lookup,
      weighted_table_compact_pushforward_compact_lookup,
      weighted_table_compact_pushforward_lookup,
      weighted_table_compact_pushforward_lookup]
    exact layer_refined_production_raw_child_output_observation cones frees plan selected
      regimes enabled value idle returns ownerWidth cache valid rep chosen fresh pickedReturn
      keyMatch rows layers histogram
      (fun candidate => if layerPlainKeyShift offset candidate = absolute then 1 else 0)
  exact shifted.trans transported

/-- A child-key continuation with the complete finite output shift.
The return-direct coordinate is joined by Boolean OR, so compaction is
performed after shifting all relative child outputs. -/
noncomputable def layerRefinedProductionShiftedChildLookup [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b))
    (ownerWidth : Nat) (parent : LayerRefinedProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (summary : LayerPlainRegimeSummary) (parentDirect parentReturnDirect : Nat)
    (childKey : LayerRefinedProductionClassKey) (layers : Nat)
    (absolute : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : Int :=
  weightedTableLookup
    (weightedTableCompact
      (weightedTablePushforward
        (layerPlainKeyShift
          (parentDirect + summary.direct, 0,
            layerDegreePositiveBit (parentReturnDirect + summary.returnDirect)))
        (weightedTableCompact
          (layerRefinedProductionCanonicalChildOutputTable cones focus acyclic ownerWidth
            parent chosen fresh pickedReturn childKey layers histogram)))) absolute

/-- One entire enabled signed regime, including its literal source rows,
equals the class dictionary bound to finite shifted count-word child
output tables. Incoming packet grouping is the next separate step. -/
theorem layer_refined_production_signed_regime_output_compiler [DecidableEq C]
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
    (layers : Nat) (absolute : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat) :
    layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes *
      ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
        (LayerNextProfiles plan selected.val) regimes).elements.map (fun rows =>
          layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected)
            (layerRawTrackedNext cones frees plan selected
              (layerCurrentRowsConfiguration plan selected regimes enabled rows) value)
            absolute histogram)).sum =
    layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes *
      weightedTableObservation
        (layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
          (layerPlainRegimeSummary cones frees plan selected regimes).previousTargets
          (layerPlainRegimeSummary cones frees plan selected regimes).olderTargets
          (layerPlainRegimeSummary cones frees plan selected regimes).previousReturn
          (layerPlainRegimeSummary cones frees plan selected regimes).olderReturn)
        (fun childKey => layerRefinedProductionShiftedChildLookup cones plan.focus plan.acyclic
          ownerWidth cache chosen fresh pickedReturn
          (layerPlainRegimeSummary cones frees plan selected regimes)
          value.direct value.returnDirect childKey layers absolute histogram) := by
  have rowEqual :
      ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
        (LayerNextProfiles plan selected.val) regimes).elements.map (fun rows =>
          layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected)
            (layerRawTrackedNext cones frees plan selected
              (layerCurrentRowsConfiguration plan selected regimes enabled rows) value)
            absolute histogram)).sum =
      ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
        (LayerNextProfiles plan selected.val) regimes).elements.map (fun rows =>
          layerRefinedProductionShiftedChildLookup cones plan.focus plan.acyclic ownerWidth cache
            chosen fresh pickedReturn (layerPlainRegimeSummary cones frees plan selected regimes)
            value.direct value.returnDirect
            (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled value
              ownerWidth cache chosen fresh pickedReturn rows) layers absolute histogram)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro rows _
    exact layer_refined_production_raw_child_absolute_output cones frees plan selected regimes
      enabled value idle returns ownerWidth cache valid rep chosen fresh pickedReturn keyMatch
      rows layers absolute histogram
  rw [rowEqual]
  have grouped := layer_refined_production_raw_child_key_observation cones frees plan selected
    regimes enabled value idle returns ownerWidth cache valid rep chosen fresh pickedReturn
    keyMatch (fun childKey => layerRefinedProductionShiftedChildLookup cones plan.focus plan.acyclic
      ownerWidth cache chosen fresh pickedReturn
      (layerPlainRegimeSummary cones frees plan selected regimes)
      value.direct value.returnDirect childKey layers absolute histogram)
  obtain ⟨previousTargets, olderTargets⟩ :=
    layer_refined_production_cohort_summary_targets cones frees plan selected regimes
  obtain ⟨previousReturn, olderReturn⟩ :=
    layer_refined_production_cohort_summary_return cones frees plan selected regimes
  rw [previousTargets, olderTargets, previousReturn, olderReturn] at grouped
  exact congrArg (fun total => layerRegimeAssignmentSign
    (layerNextTargetListing cones frees selected.val) regimes * total) grouped

/-- The original signed regime branch itself is the finite numerical
class dictionary with absolute output-key restoration. No choice of a
representative literal source assignment occurs in the continuation. -/
theorem layer_refined_production_regime_branch_compiler [DecidableEq C]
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
    (layers : Nat) (absolute : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat) :
    layerRefinedRegimeBranch cones frees layers plan selected regimes value absolute histogram =
    layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes *
      weightedTableObservation
        (layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
          (layerPlainRegimeSummary cones frees plan selected regimes).previousTargets
          (layerPlainRegimeSummary cones frees plan selected regimes).olderTargets
          (layerPlainRegimeSummary cones frees plan selected regimes).previousReturn
          (layerPlainRegimeSummary cones frees plan selected regimes).olderReturn)
        (fun childKey => layerRefinedProductionShiftedChildLookup cones plan.focus plan.acyclic
          ownerWidth cache chosen fresh pickedReturn
          (layerPlainRegimeSummary cones frees plan selected regimes)
          value.direct value.returnDirect childKey layers absolute histogram) := by
  unfold layerRefinedRegimeBranch
  rw [layer_regime_branch_raw_rows cones frees plan selected regimes enabled value
    (fun next => layerFutureRefinedTable cones frees layers
      (layerSelectionSuccessor plan selected) next absolute histogram)]
  exact layer_refined_production_signed_regime_output_compiler cones frees plan selected regimes
    enabled value idle returns ownerWidth cache valid rep chosen fresh pickedReturn keyMatch
    layers absolute histogram

/-- The complete literal signed step, across all enabled incoming
regimes, has the compiled finite class-child output at every branch.
The outer regime sum is still labeled; eliminating it through the
numeric incoming packet table is the next production bridge. -/
theorem layer_refined_production_signed_step_class_outputs [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn)
    (layers : Nat) (absolute : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedSignedStep cones frees layers plan selected value absolute histogram =
    ((layerEnabledRegimeAssignmentListing (layerNextTargetListing cones frees selected.val)
      (LayerNextProfiles plan selected.val)).elements.map (fun regimes =>
        layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes.val *
          weightedTableObservation
            (layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
              (layerPlainRegimeSummary cones frees plan selected regimes.val).previousTargets
              (layerPlainRegimeSummary cones frees plan selected regimes.val).olderTargets
              (layerPlainRegimeSummary cones frees plan selected regimes.val).previousReturn
              (layerPlainRegimeSummary cones frees plan selected regimes.val).olderReturn)
            (fun childKey => layerRefinedProductionShiftedChildLookup cones plan.focus plan.acyclic
              ownerWidth cache chosen fresh pickedReturn
              (layerPlainRegimeSummary cones frees plan selected regimes.val)
              value.direct value.returnDirect childKey layers absolute histogram))).sum := by
  rw [layer_refined_signed_step_enabled_branches]
  apply congrArg List.sum
  apply List.map_congr_left
  intro regimes _
  exact layer_refined_production_regime_branch_compiler cones frees plan selected regimes.val
    regimes.property value idle returns ownerWidth cache valid rep chosen fresh pickedReturn
    keyMatch layers absolute histogram

/-- The class dictionary may now bind a finite complete child output
table at every concrete key; this still uses semantic futures and does
not claim the recursive numerical evaluator is implemented. -/
theorem layer_refined_production_raw_child_output_table_compiler [DecidableEq C]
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
      (fun childKey => weightedTableLookup
        (layerRefinedProductionCanonicalChildOutputTable cones plan.focus plan.acyclic
          ownerWidth cache chosen fresh pickedReturn childKey layers histogram) query) := by
  have bridge := layer_refined_production_raw_child_future_compiler cones frees plan selected regimes
    enabled value idle returns ownerWidth cache valid rep chosen fresh pickedReturn keyMatch
    layers query histogram
  refine bridge.trans ?_
  apply weighted_table_observation_congr
  intro childKey
  exact (layer_refined_production_canonical_child_output_lookup cones plan.focus plan.acyclic
    ownerWidth cache chosen fresh pickedReturn childKey layers query histogram).symm

end ReducibleFlow.Formal

