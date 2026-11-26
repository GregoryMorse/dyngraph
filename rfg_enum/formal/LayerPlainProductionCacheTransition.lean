module
public import LayerPlainProductionReturnUpdate

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

theorem layer_plain_production_cache_data_ext
    (first second : LayerPlainProductionCacheData C)
    (previousCones : first.previousCones = second.previousCones)
    (olderCones : first.olderCones = second.olderCones)
    (previousPhysical : first.previousPhysical = second.previousPhysical)
    (olderPhysical : first.olderPhysical = second.olderPhysical)
    (unplacedPhysical : first.unplacedPhysical = second.unplacedPhysical)
    (returnStatus : first.returnStatus = second.returnStatus) : first = second := by
  cases first
  cases second
  cases previousCones
  cases olderCones
  cases previousPhysical
  cases olderPhysical
  cases unplacedPhysical
  cases returnStatus
  rfl

/-- Computable six-field transition key. This uses only the old key,
chosen cone bits, fresh physical count, merged old physical classes and
whether the pending return was chosen. No labels are allocated. -/
def layerPlainProductionCacheNext (old : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (merged : Bool → Nat) (returnChosen : Bool) :
    LayerPlainProductionCacheData C where
  previousCones := chosen
  olderCones c := old.previousCones c || old.olderCones c
  previousPhysical := fresh
  olderPhysical := merged
  unplacedPhysical := old.unplacedPhysical - fresh
  returnStatus := if returnChosen then 2 else old.returnStatus

theorem layer_plain_production_cache_transition_of_fields
    (before after : LayerPlainCountState C) (chosen : C → Bool) (fresh : Nat)
    (merged : Bool → Nat) (returnChosen : Prop) [Decidable returnChosen]
    (previousCones : (layerPlainProductionCacheData after).previousCones = chosen)
    (olderCones : (layerPlainProductionCacheData after).olderCones = fun c =>
      (layerPlainProductionCacheData before).previousCones c ||
        (layerPlainProductionCacheData before).olderCones c)
    (previousPhysical : (layerPlainProductionCacheData after).previousPhysical = fresh)
    (olderPhysical : (layerPlainProductionCacheData after).olderPhysical = merged)
    (unplacedPhysical : (layerPlainProductionCacheData after).unplacedPhysical =
      (layerPlainProductionCacheData before).unplacedPhysical -
        (layerPlainProductionCacheData after).previousPhysical)
    (returnStatus : layerPlainReturnStatus after =
      if returnChosen then 2 else layerPlainReturnStatus before) :
    layerPlainProductionCacheData after =
      layerPlainProductionCacheNext (layerPlainProductionCacheData before) chosen fresh merged (decide returnChosen) := by
  apply layer_plain_production_cache_data_ext
  · exact previousCones
  · exact olderCones
  · exact previousPhysical
  · exact olderPhysical
  · change (layerPlainProductionCacheData after).unplacedPhysical =
      (layerPlainProductionCacheData before).unplacedPhysical - fresh
    rw [unplacedPhysical, previousPhysical]
  · dsimp only [layerPlainProductionCacheNext, layerPlainProductionCacheData]
    by_cases hit : returnChosen
    · simpa [hit] using returnStatus
    · simpa [hit] using returnStatus

/-- All six fields of the actual supported numerical successor agree
with the production transition key. In particular, the return update
and unplaced subtraction are not assumed from a runtime trace. -/
theorem layer_plain_supported_successor_cache_exact [DecidableEq F] (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old) (summary : LayerPlainRegimeSummary)
    (matrix : LayerPlainRawMatrix frees plan selected.val old)
    (supported : layerPlainRawMatrixWeight frees plan selected.val old summary matrix ≠ 0)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) :
    layerPlainProductionCacheData
      (layerPlainSupportedNumericalSuccessor frees plan selected old summary matrix supported chosen selectionMatch) =
      layerPlainProductionCacheNext (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old))
        chosen (layerPlainRawPopulation frees plan selected.val old ((.unplaced, false), (false, true)))
        (layerPlainProductionOlderCounts (fun source cell => (matrix source cell).val))
        (decide (0 < layerPlainRawPopulation frees plan selected.val old ((.unplaced, true), (false, true)))) := by
  let before := layerPlainCountStateOfPlan frees plan old
  let counts := fun source cell => (matrix source cell).val
  have cones := layer_plain_numerical_successor_cone_cache before chosen
    (layerNumericPlainRawPopulationPushforward counts)
    (fun c hit => selected.property.1 (.inl c) ((selectionMatch c).mp hit))
    (fun a c edge hit => selected.property.2.1 a c edge ((selectionMatch c).mp hit))
    (layer_plain_raw_numeric_cohort_support frees plan selected old summary matrix supported)
    (layer_plain_raw_numeric_return_bound frees plan selected old summary matrix supported)
  have physical := layer_plain_supported_successor_physical_cache frees plan selected old valid summary matrix
    supported chosen selectionMatch
  have remaining := layer_plain_supported_successor_unplaced_sub frees plan selected old valid summary matrix
    supported chosen selectionMatch
  have returns := layer_plain_supported_successor_return_cache frees plan selected old valid summary matrix
    supported chosen selectionMatch
  exact layer_plain_production_cache_transition_of_fields before
    (layerPlainSupportedNumericalSuccessor frees plan selected old summary matrix supported chosen selectionMatch)
    chosen (layerPlainRawPopulation frees plan selected.val old ((.unplaced, false), (false, true)))
    (layerPlainProductionOlderCounts counts)
    (0 < layerPlainRawPopulation frees plan selected.val old ((.unplaced, true), (false, true)))
    cones.1 cones.2 physical.1 physical.2.1 remaining returns

end ReducibleFlow.Formal

