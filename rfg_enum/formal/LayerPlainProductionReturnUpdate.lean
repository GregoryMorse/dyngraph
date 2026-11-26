module
public import LayerPlainProductionCacheUpdate

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

theorem layer_plain_guarded_source_selected_placed_zero (populations : LayerPlainSourceTag → Nat)
    (guard : LayerNumericPlainSourceGuard populations) (cohort : LayerPlacementCohort)
    (placed : cohort ≠ .unplaced) (marked positive : Bool) :
    populations ((cohort, marked), (positive, true)) = 0 := by
  by_cases zero : populations ((cohort, marked), (positive, true)) = 0
  · exact zero
  · have nonzero : 0 < populations ((cohort, marked), (positive, true)) := by omega
    exact False.elim (placed (guard.1 _ nonzero rfl))

def layerPlainProductionVirtualCounts (populations : LayerPlainSourceTag → Nat)
    (cohort : LayerPlacementCohort) : Nat :=
  match cohort with
  | .unplaced => populations ((.unplaced, true), (false, false))
  | .previous => populations ((.unplaced, true), (false, true))
  | .older => populations ((.previous, true), (false, false)) +
      populations ((.older, true), (false, false))

def layerPlainProductionSourceVirtualTotal (populations : LayerPlainSourceTag → Nat) : Nat :=
  populations ((.unplaced, true), (false, false)) +
    populations ((.unplaced, true), (false, true)) +
    populations ((.previous, true), (false, false)) +
    populations ((.older, true), (false, false))

theorem layer_plain_production_virtual_pushforward (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (counts : LayerPlainSourceTag → Bool × Bool → Nat)
    (guard : LayerNumericPlainSourceGuard populations)
    (supported : layerNumericPlainRawMatrixWeight summary populations counts ≠ 0)
    (cohort : LayerPlacementCohort) (positive : Bool) :
    layerNumericPlainRawPopulationPushforward counts ((cohort, true), positive) =
      if positive then 0 else layerPlainProductionVirtualCounts populations cohort := by
  have selected := layer_plain_guarded_matrix_selected_placed_zero summary populations counts guard supported
  have oldPositive := layer_plain_guarded_matrix_idle_old_positive_zero summary populations counts guard supported
  have wrong := layer_plain_guarded_matrix_idle_wrong_cell_zero summary populations counts guard supported
  have row := layer_plain_guarded_matrix_idle_row summary populations counts guard supported
  cases cohort <;> cases positive <;>
    simp [layerNumericPlainRawPopulationPushforward, layerNumericPlainMergedSourceTag,
      layerPlainProductionVirtualCounts, layerPlainSourceTagListing, layerOutgoingCellClasses,
      productListing, listProduct, boolListing, layerPlacementCohortListing,
      selected .previous (by decide), selected .older (by decide),
      oldPositive .unplaced true false (Or.inr rfl), oldPositive .unplaced true true (Or.inr rfl),
      oldPositive .previous true false (Or.inr rfl),
      oldPositive .older true false (Or.inr rfl),
      wrong .unplaced true false false (Or.inr rfl) (false, true) (by decide),
      wrong .unplaced true false false (Or.inr rfl) (true, false) (by decide),
      wrong .unplaced true false false (Or.inr rfl) (true, true) (by decide),
      wrong .unplaced true false true (Or.inr rfl) (false, true) (by decide),
      wrong .unplaced true false true (Or.inr rfl) (true, false) (by decide),
      wrong .unplaced true false true (Or.inr rfl) (true, true) (by decide),
      wrong .previous true false false (Or.inr rfl) (false, true) (by decide),
      wrong .previous true false false (Or.inr rfl) (true, false) (by decide),
      wrong .previous true false false (Or.inr rfl) (true, true) (by decide),
      wrong .older true false false (Or.inr rfl) (false, true) (by decide),
      wrong .older true false false (Or.inr rfl) (true, false) (by decide),
      wrong .older true false false (Or.inr rfl) (true, true) (by decide),
      row .unplaced true false false (Or.inr rfl), row .unplaced true false true (Or.inr rfl),
      row .previous true false false (Or.inr rfl), row .older true false false (Or.inr rfl)]

/-- Source partitioning preserves the unique virtual return. It does
not introduce one marker per class or per selected regime. -/
theorem layer_plain_actual_source_virtual_total (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old) :
    layerPlainVirtualCount (layerPlainCountStateOfPlan frees plan old) =
      layerPlainProductionSourceVirtualTotal (layerPlainRawPopulation frees plan selected.val old) := by
  have guard := layer_plain_actual_source_population_guard frees plan selected old valid
  have positiveZero := layer_plain_guarded_population_idle_positive_zero
    (layerPlainRawPopulation frees plan selected.val old) guard
  have selectedZero := layer_plain_guarded_source_selected_placed_zero
    (layerPlainRawPopulation frees plan selected.val old) guard
  unfold layerPlainVirtualCount numericPopulationMarkedCount
  simp [layerPlainMergedSourceTagListing, productListing, listProduct,
    layerPlacementCohortListing, boolListing,
    layer_plain_actual_old_population_split frees plan selected.val old,
    layerPlainProductionSourceVirtualTotal,
    positiveZero .unplaced true false (Or.inr rfl), positiveZero .unplaced true true (Or.inr rfl),
    positiveZero .previous true false (Or.inr rfl), positiveZero .previous true true (Or.inr rfl),
    positiveZero .older true false (Or.inr rfl), positiveZero .older true true (Or.inr rfl),
    selectedZero .previous (by decide), selectedZero .older (by decide), Nat.add_assoc]

theorem layer_plain_actual_source_pending_count (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F) :
    layerPlainVirtualCohortCount (layerPlainCountStateOfPlan frees plan old) .unplaced =
      layerPlainRawPopulation frees plan selected.val old ((.unplaced, true), (false, false)) +
        layerPlainRawPopulation frees plan selected.val old ((.unplaced, true), (false, true)) :=
  layer_plain_actual_old_population_split frees plan selected.val old ((.unplaced, true), false)

/-- The source's return status is a literal arithmetic function of the
four live marker counts. -/
def layerPlainProductionSourceReturnStatus (populations : LayerPlainSourceTag → Nat) : Nat :=
  if layerPlainProductionSourceVirtualTotal populations = 0 then 0
  else if 0 < populations ((.unplaced, true), (false, false)) +
    populations ((.unplaced, true), (false, true)) then 1 else 2

def layerPlainProductionChildReturnStatus (populations : LayerPlainSourceTag → Nat) : Nat :=
  if layerPlainProductionSourceVirtualTotal populations = 0 then 0
  else if 0 < populations ((.unplaced, true), (false, false)) then 1 else 2

theorem layer_plain_actual_source_return_status (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old) :
    layerPlainReturnStatus (layerPlainCountStateOfPlan frees plan old) =
      layerPlainProductionSourceReturnStatus (layerPlainRawPopulation frees plan selected.val old) := by
  unfold layerPlainReturnStatus
  rw [layer_plain_actual_source_virtual_total frees plan selected old valid,
    layer_plain_actual_source_pending_count frees plan selected old]
  rfl

theorem layer_plain_supported_child_virtual_total [DecidableEq F] (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old) (summary : LayerPlainRegimeSummary)
    (matrix : LayerPlainRawMatrix frees plan selected.val old)
    (supported : layerPlainRawMatrixWeight frees plan selected.val old summary matrix ≠ 0)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) :
    layerPlainVirtualCount
      (layerPlainSupportedNumericalSuccessor frees plan selected old summary matrix supported chosen selectionMatch) =
      layerPlainProductionSourceVirtualTotal (layerPlainRawPopulation frees plan selected.val old) := by
  have guard := layer_plain_actual_source_population_guard frees plan selected old valid
  have push := layer_plain_production_virtual_pushforward summary
    (layerPlainRawPopulation frees plan selected.val old) (fun source cell => (matrix source cell).val) guard supported
  change numericPopulationMarkedCount layerPlainMergedSourceTagListing
    (layerNumericPlainRawPopulationPushforward (fun source cell => (matrix source cell).val))
    (fun tag => tag.fst.snd) = _
  simp [numericPopulationMarkedCount, layerPlainMergedSourceTagListing, productListing, listProduct,
    layerPlacementCohortListing, boolListing, push, layerPlainProductionVirtualCounts,
    layerPlainProductionSourceVirtualTotal, Nat.add_assoc]

theorem layer_plain_supported_child_return_status [DecidableEq F] (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old) (summary : LayerPlainRegimeSummary)
    (matrix : LayerPlainRawMatrix frees plan selected.val old)
    (supported : layerPlainRawMatrixWeight frees plan selected.val old summary matrix ≠ 0)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) :
    layerPlainReturnStatus
      (layerPlainSupportedNumericalSuccessor frees plan selected old summary matrix supported chosen selectionMatch) =
      layerPlainProductionChildReturnStatus (layerPlainRawPopulation frees plan selected.val old) := by
  have guard := layer_plain_actual_source_population_guard frees plan selected old valid
  have pending := layer_plain_production_virtual_pushforward summary
    (layerPlainRawPopulation frees plan selected.val old) (fun source cell => (matrix source cell).val)
    guard supported .unplaced false
  unfold layerPlainReturnStatus
  rw [layer_plain_supported_child_virtual_total frees plan selected old valid summary matrix supported chosen selectionMatch]
  change (if layerPlainProductionSourceVirtualTotal _ = 0 then 0
    else if 0 < layerNumericPlainRawPopulationPushforward (fun source cell => (matrix source cell).val)
      ((.unplaced, true), false) then 1 else 2) = _
  rw [pending]
  rfl

theorem layer_plain_return_status_lift (pending selected previous older : Nat)
    (bound : pending + selected + previous + older ≤ 1) :
    (if pending + selected + previous + older = 0 then 0 else if 0 < pending then 1 else 2) =
      if 0 < selected then 2
      else (if pending + selected + previous + older = 0 then 0 else if 0 < pending + selected then 1 else 2) := by
  by_cases hit : 0 < selected
  · have pendingZero : pending = 0 := by omega
    have nonzero : pending + selected + previous + older ≠ 0 := by omega
    rw [if_neg nonzero, if_pos hit, pendingZero]
    simp
  · have selectedZero : selected = 0 := by omega
    simp [selectedZero]

/-- The sixth cache field is the literal production next_rstat update:
selecting the pending return makes it placed; otherwise it is unchanged. -/
theorem layer_plain_supported_successor_return_cache [DecidableEq F] (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old) (summary : LayerPlainRegimeSummary)
    (matrix : LayerPlainRawMatrix frees plan selected.val old)
    (supported : layerPlainRawMatrixWeight frees plan selected.val old summary matrix ≠ 0)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) :
    layerPlainReturnStatus
      (layerPlainSupportedNumericalSuccessor frees plan selected old summary matrix supported chosen selectionMatch) =
      if 0 < layerPlainRawPopulation frees plan selected.val old ((.unplaced, true), (false, true)) then 2
      else layerPlainReturnStatus (layerPlainCountStateOfPlan frees plan old) := by
  have massBound : layerPlainProductionSourceVirtualTotal
      (layerPlainRawPopulation frees plan selected.val old) ≤ 1 := by
    rw [← layer_plain_actual_source_virtual_total frees plan selected old valid]
    exact (layerPlainCountStateOfPlan frees plan old).returnBound
  rw [layer_plain_supported_child_return_status frees plan selected old valid summary matrix supported chosen selectionMatch,
    layer_plain_actual_source_return_status frees plan selected old valid]
  unfold layerPlainProductionChildReturnStatus layerPlainProductionSourceReturnStatus
  dsimp only [layerPlainProductionSourceVirtualTotal] at massBound
  by_cases hit : 0 < layerPlainRawPopulation frees plan selected.val old ((.unplaced, true), (false, true))
  · have pendingZero : layerPlainRawPopulation frees plan selected.val old
        ((.unplaced, true), (false, false)) = 0 := by omega
    have nonzero : layerPlainProductionSourceVirtualTotal
        (layerPlainRawPopulation frees plan selected.val old) ≠ 0 := by
      unfold layerPlainProductionSourceVirtualTotal
      omega
    rw [if_pos hit, if_neg nonzero, pendingZero]
    simp
  · have selectedZero : layerPlainRawPopulation frees plan selected.val old
        ((.unplaced, true), (false, true)) = 0 := by omega
    rw [if_neg hit, selectedZero, Nat.add_zero]

end ReducibleFlow.Formal

