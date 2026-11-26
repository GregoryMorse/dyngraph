module
public import LayerPlainProductionActiveNumericalStep
public import LayerPlainProductionCacheTransition

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

theorem layer_plain_active_source_exhaustive (tag : LayerPlainProductionActiveSource) :
    tag.val = ((.previous, false), (false, false)) ∨
      tag.val = ((.previous, false), (true, false)) ∨
      tag.val = ((.older, false), (false, false)) ∨
      tag.val = ((.older, false), (true, false)) := by
  have member := List.mem_filter.mpr ⟨layerPlainSourceTagListing.complete tag.val, tag.property⟩
  rw [layer_plain_active_source_tags] at member
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using member

/-- Selecting a new layer never splits the already-placed physical
classes. Their unselected row counts are the parent's literal cache counts. -/
theorem layer_plain_production_placed_source_population (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old)
    (cohort : LayerPlacementCohort) (placed : cohort ≠ .unplaced) (positive : Bool) :
    layerPlainRawPopulation frees plan selected.val old ((cohort, false), (positive, false)) =
      layerPlainPhysicalPopulation (layerPlainCountStateOfPlan frees plan old) cohort positive := by
  have split := layer_plain_actual_old_population_split frees plan selected.val old ((cohort, false), positive)
  have zero := layer_plain_selected_placed_population_zero
    (layerPlainRawPopulation frees plan selected.val old)
    (layer_plain_actual_source_population_guard frees plan selected old valid)
    ((cohort, false), (positive, true)) rfl placed
  change layerPlainPhysicalPopulation (layerPlainCountStateOfPlan frees plan old) cohort positive =
    layerPlainRawPopulation frees plan selected.val old ((cohort, false), (positive, false)) +
      layerPlainRawPopulation frees plan selected.val old ((cohort, false), (positive, true)) at split
  rw [zero, Nat.add_zero] at split
  exact split.symm

theorem layer_plain_production_previous_positive_source_zero (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations) :
    layerPlainRawPopulation frees plan selected.val old ((.previous, false), (true, false)) = 0 :=
  (layer_plain_production_placed_source_population frees plan selected old valid .previous (by decide) true).trans
    (layer_plain_guard_physical_previous_positive_zero (layerPlainCountStateOfPlan frees plan old) guard)

/-- The four physical populations consumed by _both_cls, computed
solely from the six-field cache. The previous positive class is empty. -/
def layerPlainProductionCacheActivePopulation (cache : LayerPlainProductionCacheData C)
    (tag : LayerPlainSourceTag) : Nat :=
  match tag.fst.fst with
  | .unplaced => 0
  | .previous => if tag.snd.fst then 0 else cache.previousPhysical
  | .older => cache.olderPhysical tag.snd.fst

/-- The cache-only four-row input is identified with the actual source
fibers, rather than asserted as a second transition specification. -/
theorem layer_plain_production_active_cache_population (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations)
    (tag : LayerPlainProductionActiveSource) :
    layerPlainRawPopulation frees plan selected.val old tag.val =
      layerPlainProductionCacheActivePopulation
        (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)) tag.val := by
  rcases layer_plain_active_source_exhaustive tag with same | same | same | same
  · rw [same]
    exact layer_plain_production_placed_source_population frees plan selected old valid .previous (by decide) false
  · rw [same]
    exact layer_plain_production_previous_positive_source_zero frees plan selected old valid guard
  · rw [same]
    exact layer_plain_production_placed_source_population frees plan selected old valid .older (by decide) false
  · rw [same]
    exact layer_plain_production_placed_source_population frees plan selected old valid .older (by decide) true

def layerPlainProductionPacketUnrestricted (cone : LayerConePickerKey) (fresh : LayerFreshPacketCounts) : Nat :=
  cone.fst + layerFreshPacketPrevious fresh

def layerPlainProductionPacketPinned (cone : LayerConePickerKey) (fresh : LayerFreshPacketCounts) : Nat :=
  cone.snd.fst + fresh (true, false) + fresh (true, true)

theorem layer_plain_packet_production_targets (cone : LayerConePickerKey) (fresh : LayerFreshPacketCounts)
    (previousReturn olderReturn : Bool) (returnDirect : Nat) :
    (layerPlainPacketSummary cone fresh previousReturn olderReturn returnDirect).previousTargets =
        layerPlainProductionPacketUnrestricted cone fresh ∧
      (layerPlainPacketSummary cone fresh previousReturn olderReturn returnDirect).olderTargets =
        layerPlainProductionPacketUnrestricted cone fresh + layerPlainProductionPacketPinned cone fresh := by
  constructor
  · rfl
  · simp [layerPlainPacketSummary, layerPlainProductionPacketUnrestricted,
      layerPlainProductionPacketPinned, layerFreshPacketPrevious, layerFreshPacketOlder,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem layer_plain_packet_production_return_direct (cone : LayerConePickerKey) (fresh : LayerFreshPacketCounts)
    (previousReturn olderReturn : Bool) (returnDirect : Nat) :
    (layerPlainPacketSummary cone fresh previousReturn olderReturn returnDirect).previousReturn = previousReturn ∧
      (layerPlainPacketSummary cone fresh previousReturn olderReturn returnDirect).olderReturn = olderReturn ∧
      (layerPlainPacketSummary cone fresh previousReturn olderReturn returnDirect).direct =
        cone.snd.snd + layerFreshPacketDirect fresh + returnDirect ∧
      (layerPlainPacketSummary cone fresh previousReturn olderReturn returnDirect).returnDirect = returnDirect :=
  ⟨rfl, rfl, rfl, rfl⟩

end ReducibleFlow.Formal

