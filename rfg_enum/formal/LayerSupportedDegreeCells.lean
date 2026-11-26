module
public import LayerCounterPopulationFuture

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem layer_degree_cell_supported_row (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F)
    (cell : LayerCurrentDegreeCell cones frees plan selected regimes f)
    (supported : layerCurrentDegreeCellCoefficient cones frees plan selected regimes f cell ≠ 0) :
    ∃ row, layerCurrentDegreeTag cones frees plan selected regimes f row = cell := by
  let rows := predicateListing (layerCurrentSourceTargetListing cones frees plan selected regimes f).elements
    (layerCurrentSourceTargetListing cones frees plan selected regimes f).complete
  let fiber := tagFiberListing rows (layerCurrentDegreeTag cones frees plan selected regimes f) cell
  have count := layer_current_source_degree_tag_count cones frees plan selected regimes f cell
  change finiteCardinality ⟨fiber⟩ = layerCurrentDegreeCellCoefficient cones frees plan selected regimes f cell at count
  rw [cardinality_from_listing _ fiber] at count
  cases listed : fiber.elements with
  | nil =>
    have zero : layerCurrentDegreeCellCoefficient cones frees plan selected regimes f cell = 0 := by
      rw [← count, listed]
      rfl
    exact False.elim (supported zero)
  | cons row _ => exact ⟨row.val, row.property⟩

theorem layer_degree_cells_supported_rows (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected regimes f)
    (supported : (frees.elements.map (fun f =>
      layerCurrentDegreeCellCoefficient cones frees plan selected regimes f (cells f))).prod ≠ 0) :
    ∃ rows : LayerRegimeSourceRows (LayerNextProfiles plan selected) regimes,
      ∀ f, layerCurrentDegreeTag cones frees plan selected regimes f (rows f) = cells f := by
  have each : ∀ f, ∃ row, layerCurrentDegreeTag cones frees plan selected regimes f row = cells f := by
    intro f
    apply layer_degree_cell_supported_row cones frees plan selected regimes f (cells f)
    intro zero
    exact supported (list_product_zero_member (List.mem_map.mpr ⟨f, frees.complete f, zero⟩))
  exact ⟨fun f => Classical.choose (each f), fun f => Classical.choose_spec (each f)⟩

/-- Every nonzero cell branch is a literal eligible source-row branch,
so it inherits raw signed one-shot return safety. No accepted-history
or sign-positivity hypothesis is used. -/
theorem layer_supported_degree_values_return_invariant (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (old : LayerTrackedValues F) (valid : LayerReturnCounterInvariant plan old)
    (cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (supported : (frees.elements.map (fun f =>
      layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f (cells f))).prod ≠ 0) :
    LayerReturnCounterInvariant (layerSelectionSuccessor plan selected)
      (layerCurrentDegreeValues cones frees plan selected regimes old cells) := by
  obtain ⟨rows, tags⟩ := layer_degree_cells_supported_rows cones frees plan selected.val regimes cells supported
  have nextValid := layer_raw_return_counter_invariant_next cones frees plan selected
    (layerCurrentRowsConfiguration plan selected regimes enabled rows) old valid
  rw [layer_current_degree_values_raw] at nextValid
  have same : (fun f => layerCurrentDegreeTag cones frees plan selected.val regimes f (rows f)) = cells := funext tags
  rw [same] at nextValid
  exact nextValid

theorem layer_blocked_source_degree_cell_zero (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F)
    (blocked : ∀ target, ¬ LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f target)
    (cell : LayerCurrentDegreeCell cones frees plan selected regimes f)
    (supported : layerCurrentDegreeCellCoefficient cones frees plan selected regimes f cell ≠ 0) :
    cell.fst.val = 0 ∧ cell.snd = false := by
  have count : (subtypeListing (layerCurrentSourceTargetListing cones frees plan selected regimes f)
      (LayerCurrentSourcePhysical plan selected regimes f)).elements.length = 0 := by
    cases listed : (subtypeListing (layerCurrentSourceTargetListing cones frees plan selected regimes f)
      (LayerCurrentSourcePhysical plan selected regimes f)).elements with
    | nil => rfl
    | cons target _ => exact False.elim (blocked target.val.val target.val.property)
  have bound := cell.fst.isLt
  have zero : cell.fst.val = 0 := by omega
  have ineligible : singleReturnEligible (LayerCurrentSourcePhysical plan selected regimes f) = false := by
    cases shape : singleReturnEligible (LayerCurrentSourcePhysical plan selected regimes f) with
    | false => rfl
    | true =>
      obtain ⟨r, _, chosen, allowed⟩ := (layer_current_source_return_eligible plan selected regimes f).mp shape
      exact False.elim (blocked ⟨.inr r, chosen⟩ allowed)
  refine ⟨zero, ?_⟩
  cases shape : cell.snd with
  | false => rfl
  | true =>
    have coefficient : layerCurrentDegreeCellCoefficient cones frees plan selected regimes f cell = 0 := by
      simp [layerCurrentDegreeCellCoefficient, layerOutgoingDegreeCoefficient, shape, ineligible]
    exact False.elim (supported coefficient)

/-- Sources still unplaced, and the virtual return source, never emit.
This support invariant starts at zero and is maintained before the
signed cancellation, where no accepted past history is available. -/
def LayerIdleSourceCounterInvariant (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) : Prop :=
  ∀ f, plan.position (.inr f) = 0 ∨ plan.ret = some f → value.degree f = 0 ∧ value.returnShots f = 0

theorem layer_zero_idle_source_counter_invariant (plan : LayerPrefixPlan C F) :
    LayerIdleSourceCounterInvariant plan (layerZeroTrackedValues F) := fun _ _ => ⟨rfl, rfl⟩

theorem layer_supported_idle_source_values_zero (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old)
    (cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (supported : (frees.elements.map (fun f =>
      layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f (cells f))).prod ≠ 0)
    (f : F) (idle : plan.position (.inr f) = 0 ∨ plan.ret = some f) :
    (layerCurrentDegreeValues cones frees plan selected regimes old cells).degree f = 0 ∧
      (layerCurrentDegreeValues cones frees plan selected regimes old cells).returnShots f = 0 := by
  have nonzero : layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f (cells f) ≠ 0 := by
    intro zero
    exact supported (list_product_zero_member (List.mem_map.mpr ⟨f, frees.complete f, zero⟩))
  have blocked : ∀ target, ¬ LayerRegimeFreeAllowed (LayerNextProfiles plan selected.val) regimes f target := by
    rcases idle with unplaced | isReturn
    · exact layer_next_unplaced_source_never_allowed plan selected.val regimes f unplaced
    · exact layer_next_return_source_never_allowed plan selected.val regimes f isReturn
  have added := layer_blocked_source_degree_cell_zero cones frees plan selected.val regimes f blocked (cells f) nonzero
  have before := valid f idle
  change old.degree f + (cells f).fst.val = 0 ∧ old.returnShots f + bitValue (cells f).snd = 0
  rw [before.1, before.2, added.1, added.2]
  exact ⟨rfl, rfl⟩

theorem layer_supported_degree_values_idle_invariant (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old)
    (cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (supported : (frees.elements.map (fun f =>
      layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f (cells f))).prod ≠ 0) :
    LayerIdleSourceCounterInvariant (layerSelectionSuccessor plan selected)
      (layerCurrentDegreeValues cones frees plan selected regimes old cells) := by
  intro f idle
  apply layer_supported_idle_source_values_zero cones frees plan selected regimes old valid cells supported f
  rcases idle with unplaced | isReturn
  · change layerPlacementNextPosition plan.position plan.depth selected.val (.inr f) = 0 at unplaced
    exact Or.inl ((layer_placement_next_unplaced plan.position plan.depth selected.val (.inr f)).mp unplaced).1
  · exact Or.inr isReturn

theorem layer_supported_fresh_previous_zero (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old)
    (cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (supported : (frees.elements.map (fun f =>
      layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f (cells f))).prod ≠ 0)
    (f : F) (chosen : selected.val (.inr f)) :
    (layerCurrentDegreeValues cones frees plan selected regimes old cells).degree f = 0 ∧
      (layerCurrentDegreeValues cones frees plan selected regimes old cells).returnShots f = 0 :=
  layer_supported_idle_source_values_zero cones frees plan selected regimes old valid cells supported f
    (Or.inl (selected.property.1 (.inr f) chosen))

theorem layer_successor_previous_iff_selected (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (f : F) :
    layerPlacementCohort (layerSelectionSuccessor plan selected) (.inr f) = .previous ↔
      selected.val (.inr f) := by
  unfold layerSelectionSuccessor
  rw [layer_placement_cohort_next]
  by_cases chosen : selected.val (.inr f)
  · simp [chosen]
  · by_cases unplaced : layerPlacementCohort plan (.inr f) = .unplaced <;> simp [chosen, unplaced]

theorem layer_supported_previous_cohort_zero (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old)
    (cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (supported : (frees.elements.map (fun f =>
      layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f (cells f))).prod ≠ 0)
    (f : F) (previous : layerPlacementCohort (layerSelectionSuccessor plan selected) (.inr f) = .previous) :
    (layerCurrentDegreeValues cones frees plan selected regimes old cells).degree f = 0 ∧
      (layerCurrentDegreeValues cones frees plan selected regimes old cells).returnShots f = 0 :=
  layer_supported_fresh_previous_zero cones frees plan selected regimes old valid cells supported f
    ((layer_successor_previous_iff_selected plan selected f).mp previous)

theorem layer_supported_refined_population_future (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (old : LayerTrackedValues F) (valid : LayerReturnCounterInvariant plan old)
    (first second : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (firstSupported : (frees.elements.map (fun f =>
      layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f (first f))).prod ≠ 0)
    (secondSupported : (frees.elements.map (fun f =>
      layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f (second f))).prod ≠ 0)
    (same : ∀ tag, layerCounterMatrixPopulation cones frees plan selected.val old regimes
        (fun value => (value.fst, layerDegreePositiveBit value.snd))
        (layerCounterDegreeMatrix cones frees plan selected.val old regimes first) tag =
      layerCounterMatrixPopulation cones frees plan selected.val old regimes
        (fun value => (value.fst, layerDegreePositiveBit value.snd))
        (layerCounterDegreeMatrix cones frees plan selected.val old regimes second) tag)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFuturePlainEvaluation cones frees (layerSelectionSuccessor plan selected)
      (layerCurrentDegreeValues cones frees plan selected regimes old first) key =
      layerFuturePlainEvaluation cones frees (layerSelectionSuccessor plan selected)
        (layerCurrentDegreeValues cones frees plan selected regimes old second) key ∧
    layerFutureRefinedPopulationEvaluation cones frees (layerSelectionSuccessor plan selected)
      (layerCurrentDegreeValues cones frees plan selected regimes old first) key histogram =
      layerFutureRefinedPopulationEvaluation cones frees (layerSelectionSuccessor plan selected)
        (layerCurrentDegreeValues cones frees plan selected regimes old second) key histogram := by
  have firstValid := layer_supported_degree_values_return_invariant cones frees plan selected regimes enabled old valid
    first firstSupported
  have secondValid := layer_supported_degree_values_return_invariant cones frees plan selected regimes enabled old valid
    second secondSupported
  exact layer_counter_population_refined_future cones frees plan selected old regimes first second
    (fun f => (firstValid.shots f).1) (fun f => (secondValid.shots f).1) firstValid.direct.1 same key histogram

end ReducibleFlow.Formal

