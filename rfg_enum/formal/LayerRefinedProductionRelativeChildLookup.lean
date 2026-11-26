module
public import LayerRefinedProductionRelativeOutput

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

/-- Shifting a relative child output commutes with the old-shot query
at every finite table lookup. Boolean OR may merge arbitrary keys. -/
theorem weighted_table_refined_relative_shift_lookup
    (oldShots addedShots direct : Nat) (returnDirect : Bool)
    (table : FiniteWeightedTable (Nat × Nat × Bool)) (key : Nat × Nat × Bool) :
    weightedTableLookup
      (weightedTableCompact (weightedTablePushforward (layerPlainKeyShift (direct, 0, returnDirect))
        (weightedTableCompact (weightedTablePushforward
          (layerRefinedRelativeQuery (oldShots + addedShots)) table))))
      (layerRefinedRelativeQuery oldShots key) =
    weightedTableLookup
      (weightedTableCompact (weightedTablePushforward
        (layerPlainKeyShift (direct, addedShots, returnDirect)) (weightedTableCompact table))) key := by
  rw [weighted_table_compact_pushforward_compact_lookup,
    weighted_table_compact_pushforward_lookup, weighted_table_pushforward_observation,
    weighted_table_compact_pushforward_lookup, weighted_table_compact_observation]
  unfold weightedTableObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  dsimp only
  rw [← layer_refined_relative_query_shift oldShots addedShots direct returnDirect entry.fst]
  simp only [layer_refined_relative_query_injective]

/-- Semantic relative output table on a numerical cache, constructed
from count words. This is the specification for the recursive evaluator. -/
noncomputable def layerRefinedProductionCacheRelativeSpec [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C) (layers : Nat)
    (histogram : (Nat × Bool) → Nat) : FiniteWeightedTable (Nat × Nat × Bool) :=
  if valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache then
    layerRefinedRelativeOutputTable cones (layerRefinedCanonicalSourceListing cache) layers
      (layerRefinedCanonicalPlan cones focus acyclic cache valid.plain)
      (layerRefinedCanonicalValues cache) histogram
  else []

theorem layer_refined_canonical_stored_shots [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache) :
    layerTrackedReturnIndegree (layerRefinedCanonicalSourceListing cache)
      (layerRefinedCanonicalValues cache) = layerRefinedProductionClassShots cache.olderPhysical :=
  layer_refined_production_prefix_stored_shots (layerRefinedCanonicalSourceListing cache)
    (layerRefinedCanonicalPlan cones focus acyclic cache valid.plain) (layerRefinedCanonicalValues cache)
    (layer_refined_canonical_idle cones focus acyclic cache valid.plain)
    (layer_refined_canonical_return_invariant cones focus acyclic ownerWidth cache valid)
    cache (layer_refined_canonical_prefix_rep cones focus acyclic ownerWidth cache valid)

/-- The relative count-word cache specification agrees with every
actual represented prefix under arbitrary complete output observations. -/
theorem layer_refined_actual_cache_relative_observation [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (occupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan value))
    (layers : Nat) (histogram : (Nat × Bool) → Nat) (observe : (Nat × Nat × Bool) → Int) :
    weightedTableObservation
      (layerRefinedRelativeOutputTable cones frees layers plan value histogram) observe =
    weightedTableObservation
      (layerRefinedProductionCacheRelativeSpec cones plan.focus plan.acyclic ownerWidth cache
        layers histogram) observe := by
  unfold layerRefinedProductionCacheRelativeSpec
  rw [dite_eq_left valid]
  exact layer_refined_production_cache_relative_output_observation cones frees
    (layerRefinedCanonicalSourceListing cache) plan
    (layerRefinedCanonicalPlan cones plan.focus plan.acyclic cache valid.plain)
    value (layerRefinedCanonicalValues cache) idle
    (layer_refined_canonical_idle cones plan.focus plan.acyclic cache valid.plain)
    cache rep (layer_refined_canonical_prefix_rep cones plan.focus plan.acyclic ownerWidth cache valid)
    occupied (layer_refined_canonical_occupied cones plan.focus plan.acyclic ownerWidth cache valid)
    returns (layer_refined_canonical_return_invariant cones plan.focus plan.acyclic ownerWidth cache valid)
    (fun _ => rfl) layers histogram observe

theorem layer_refined_actual_cache_relative_lookup [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (occupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan value))
    (layers : Nat) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableLookup
      (layerRefinedProductionCacheRelativeSpec cones plan.focus plan.acyclic ownerWidth cache
        layers histogram) key =
    layerRefinedRelativeTable cones frees layers plan value key histogram := by
  have observed := layer_refined_actual_cache_relative_observation cones frees plan value idle returns
    ownerWidth cache valid rep occupied layers histogram
    (fun candidate => if candidate = key then 1 else 0)
  exact observed.symm.trans (layer_refined_relative_output_table_lookup cones frees layers plan
    value key histogram)

theorem layer_refined_production_canonical_child_relative_restore [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (ownerWidth : Nat)
    (parent : LayerRefinedProductionCacheData C) (chosen : C → Bool)
    (fresh : Nat) (pickedReturn : Bool) (childKey : LayerRefinedProductionClassKey)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth
      (layerRefinedProductionCacheNext parent chosen fresh childKey.fst pickedReturn))
    (layers : Nat) (histogram : (Nat × Bool) → Nat) :
    layerRefinedProductionCanonicalChildOutputTable cones focus acyclic ownerWidth parent
      chosen fresh pickedReturn childKey layers histogram =
    weightedTablePushforward
      (layerRefinedRelativeQuery (layerRefinedProductionClassShots childKey.fst))
      (layerRefinedProductionCacheRelativeSpec cones focus acyclic ownerWidth
        (layerRefinedProductionCacheNext parent chosen fresh childKey.fst pickedReturn) layers histogram) := by
  unfold layerRefinedProductionCanonicalChildOutputTable layerRefinedProductionCacheRelativeSpec
  rw [dite_eq_left valid, dite_eq_left valid]
  have restored := layer_refined_relative_output_table_restore cones
    (layerRefinedCanonicalSourceListing
      (layerRefinedProductionCacheNext parent chosen fresh childKey.fst pickedReturn)) layers
    (layerRefinedCanonicalPlan cones focus acyclic _ valid.plain)
    (layerRefinedCanonicalValues _) histogram
  rw [layer_refined_canonical_stored_shots cones focus acyclic ownerWidth _ valid] at restored
  exact restored.symm

/-- The child continuation used by the relative recursive table. -/
noncomputable def layerRefinedProductionRelativeChildDataLookup [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (ownerWidth : Nat)
    (layers : Nat) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat)
    (data : LayerRefinedProductionCacheData C × (Nat × Nat × Bool)) : Int :=
  weightedTableLookup
    (weightedTableCompact (weightedTablePushforward (layerPlainKeyShift data.snd)
      (weightedTableCompact (layerRefinedProductionCacheRelativeSpec cones focus acyclic ownerWidth
        data.fst layers histogram)))) key

/-- Each supported numerical class entry restores exactly the same
full keyed continuation through its executable newly-emitted offset. -/
theorem layer_refined_production_supported_relative_child_lookup [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn) (summary : LayerPlainRegimeSummary)
    (guard : LayerProductionIncomingGuard ((cones.elements.filter chosen).length + fresh)
      pickedReturn summary) (entry : LayerRefinedProductionClassKey × Int)
    (member : entry ∈ layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh
      pickedReturn summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn)
    (layers : Nat) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerRefinedProductionShiftedChildLookup cones focus acyclic ownerWidth cache chosen fresh pickedReturn
      summary 0 0 entry.fst layers
      (layerRefinedRelativeQuery (layerRefinedProductionClassShots cache.olderPhysical) key) histogram =
    layerRefinedProductionRelativeChildDataLookup cones focus acyclic ownerWidth layers key histogram
      (layerRefinedProductionClassTransition cache chosen fresh pickedReturn summary entry.fst) := by
  let child := layerRefinedProductionClassChild cones focus ownerWidth cache valid chosen fresh pickedReturn
    legal summary guard ⟨entry, member⟩
  have restored := layer_refined_production_canonical_child_relative_restore cones focus acyclic
    ownerWidth cache chosen fresh pickedReturn entry.fst child.property.1 layers histogram
  have shots := layer_refined_production_fixed_child_stored_shots cones focus ownerWidth cache valid
    chosen fresh pickedReturn legal summary guard entry member
  rw [shots] at restored
  unfold layerRefinedProductionShiftedChildLookup layerRefinedProductionRelativeChildDataLookup
  rw [restored]
  simp only [Nat.zero_add]
  rw [layer_refined_production_class_transition_offset]
  exact weighted_table_refined_relative_shift_lookup _ _ _ _ _ key

/-- Exact original noninitial signed step at a parent-relative query,
observed through the executable coalesced descending-child dictionary. -/
theorem layer_refined_production_noninitial_relative_child_dictionary [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (later : plan.depth ≠ 0)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn)
    (layers : Nat) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedSignedStep cones frees layers plan selected (layerRelativeRefinedValue value)
      (layerRefinedRelativeQuery (layerTrackedReturnIndegree frees value) key) histogram =
    weightedTableObservation
      (layerRefinedProductionCompactIncomingChildTable cones plan.focus ownerWidth cache valid chosen
        fresh pickedReturn (layer_refined_production_prefix_actual_selection_legal frees plan value idle
          cache rep selected chosen fresh pickedReturn keyMatch))
      (fun child => layerRefinedProductionRelativeChildDataLookup cones plan.focus plan.acyclic
        ownerWidth layers key histogram child.val) := by
  have normalizedIdle : LayerIdleSourceCounterInvariant plan (layerRelativeRefinedValue value) := idle
  have normalizedRep : LayerRefinedProductionPrefixRep frees plan (layerRelativeRefinedValue value) cache :=
    ⟨rep.previousCones, rep.olderCones, rep.previousPhysical, rep.previousZero,
      rep.olderPhysical, rep.unplacedPhysical, rep.returnStatus⟩
  have normalizedReturns := layer_relative_refined_return_invariant plan value returns
  have compiled := layer_refined_production_noninitial_incoming_compiler cones frees plan selected later
    (layerRelativeRefinedValue value) normalizedIdle normalizedReturns ownerWidth cache valid normalizedRep
    chosen fresh pickedReturn keyMatch layers
    (layerRefinedRelativeQuery (layerTrackedReturnIndegree frees value) key) histogram
  rw [layer_refined_production_prefix_stored_shots frees plan value idle returns cache rep] at compiled
  let legal := layer_refined_production_prefix_actual_selection_legal frees plan value idle cache rep
    selected chosen fresh pickedReturn keyMatch
  let observe := layerRefinedProductionRelativeChildDataLookup cones plan.focus plan.acyclic
    ownerWidth layers key histogram
  have dictionary := layer_refined_production_compact_incoming_child_table_observation cones plan.focus
    ownerWidth cache valid chosen fresh pickedReturn legal observe
  rw [layer_refined_production_prefix_stored_shots frees plan value idle returns cache rep]
  refine compiled.trans (Eq.trans ?_ dictionary.symm)
  unfold weightedTableObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro packet packetMember
  have guard := layer_plain_production_incoming_table_guard cones plan.focus
    (layerRefinedProductionCachePlain cache) chosen fresh pickedReturn packet packetMember
  apply congrArg (fun total => packet.snd * total)
  unfold layerRefinedProductionClassOutputContinuation weightedTableObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry member
  apply congrArg (fun total => entry.snd * total)
  exact layer_refined_production_supported_relative_child_lookup cones plan.focus plan.acyclic ownerWidth
    cache valid chosen fresh pickedReturn legal packet.fst guard entry member layers key histogram

end ReducibleFlow.Formal

