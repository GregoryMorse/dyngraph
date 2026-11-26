module
public import LayerCounterIdlePopulationSupport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {C : Type u} {F : Type w} {I : Type z}

open Classical

theorem layer_supported_fresh_class_iff (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old)
    (project : Nat × Nat → I) (cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (supported : (frees.elements.map (fun f =>
      layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f (cells f))).prod ≠ 0) (f : F) :
    layerFreeCohortValueTag (layerSelectionSuccessor plan selected)
      (fun g => project ((layerCurrentDegreeValues cones frees plan selected regimes old cells).degree g,
        (layerCurrentDegreeValues cones frees plan selected regimes old cells).returnShots g)) f =
        ((.previous, false), project (0, 0)) ↔
      selected.val (.inr f) ∧ plan.ret ≠ some f := by
  constructor
  · intro hit
    have cohort := congrArg (fun output => output.fst.fst) hit
    have returnMarker := congrArg (fun output => output.fst.snd) hit
    refine ⟨(layer_successor_previous_iff_selected plan selected f).mp cohort, ?_⟩
    intro isReturn
    have yes : decide ((layerSelectionSuccessor plan selected).ret = some f) = true := decide_eq_true isReturn
    exact Bool.noConfusion (yes.symm.trans returnMarker)
  · rintro ⟨chosen, ordinary⟩
    have zero := layer_supported_fresh_previous_zero cones frees plan selected regimes old valid cells supported f chosen
    apply Prod.ext
    · apply Prod.ext
      · exact (layer_successor_previous_iff_selected plan selected f).mpr chosen
      · exact decide_eq_false ordinary
    · exact congrArg project (Prod.ext zero.1 zero.2)

/-- The computed new previous population is exactly k_f copies of the
fresh zero-counter class, excluding the optional virtual return. -/
theorem layer_counter_matrix_fresh_population_count (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old)
    (project : Nat × Nat → I) (matrix : LayerCounterDegreeMatrix cones frees plan selected.val old regimes)
    (supported : layerCounterDegreeMatrixCoefficient cones frees plan selected.val old regimes matrix ≠ 0) :
    layerCounterMatrixPopulation cones frees plan selected.val old regimes project matrix
      ((.previous, false), project (0, 0)) =
        selectionSize frees.elements (fun f => selected.val (.inr f) ∧ plan.ret ≠ some f) := by
  obtain ⟨cells, named, nonzero⟩ :=
    layer_supported_counter_matrix_realization cones frees plan selected.val old regimes matrix supported
  have count := layer_counter_matrix_population_actual cones frees plan selected old regimes project cells
    ((.previous, false), project (0, 0))
  rw [named] at count
  rw [← count]
  have masks : (fun f => layerFreeCohortValueTag (layerSelectionSuccessor plan selected)
      (fun g => project ((layerCurrentDegreeValues cones frees plan selected regimes old cells).degree g,
        (layerCurrentDegreeValues cones frees plan selected regimes old cells).returnShots g)) f =
          ((.previous, false), project (0, 0))) =
      (fun f => selected.val (.inr f) ∧ plan.ret ≠ some f) := by
    funext f
    exact propext (layer_supported_fresh_class_iff cones frees plan selected regimes old valid project cells nonzero f)
  change (subtypeListing frees _).elements.length = _
  rw [masks, selection_size_listing]

theorem layer_supported_unplaced_class_iff (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old)
    (project : Nat × Nat → I) (cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (supported : (frees.elements.map (fun f =>
      layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f (cells f))).prod ≠ 0) (f : F) :
    layerFreeCohortValueTag (layerSelectionSuccessor plan selected)
      (fun g => project ((layerCurrentDegreeValues cones frees plan selected regimes old cells).degree g,
        (layerCurrentDegreeValues cones frees plan selected regimes old cells).returnShots g)) f =
        ((.unplaced, false), project (0, 0)) ↔
      plan.position (.inr f) = 0 ∧ ¬ selected.val (.inr f) ∧ plan.ret ≠ some f := by
  constructor
  · intro hit
    have cohort := congrArg (fun output => output.fst.fst) hit
    have returnMarker := congrArg (fun output => output.fst.snd) hit
    have unplaced := (layer_placement_cohort_unplaced (layerSelectionSuccessor plan selected) (.inr f)).mp cohort
    change layerPlacementNextPosition plan.position plan.depth selected.val (.inr f) = 0 at unplaced
    have before := (layer_placement_next_unplaced plan.position plan.depth selected.val (.inr f)).mp unplaced
    refine ⟨before.1, before.2, ?_⟩
    intro isReturn
    have yes : decide ((layerSelectionSuccessor plan selected).ret = some f) = true := decide_eq_true isReturn
    exact Bool.noConfusion (yes.symm.trans returnMarker)
  · rintro ⟨unplaced, notChosen, ordinary⟩
    have nextUnplaced : (layerSelectionSuccessor plan selected).position (.inr f) = 0 :=
      (layer_placement_next_unplaced plan.position plan.depth selected.val (.inr f)).mpr ⟨unplaced, notChosen⟩
    have zero := layer_supported_idle_source_values_zero cones frees plan selected regimes old valid cells supported f
      (Or.inl unplaced)
    apply Prod.ext
    · apply Prod.ext
      · exact (layer_placement_cohort_unplaced (layerSelectionSuccessor plan selected) (.inr f)).mpr nextUnplaced
      · exact decide_eq_false ordinary
    · exact congrArg project (Prod.ext zero.1 zero.2)

/-- The computed unplaced population is u-k_f, in the same forced
zero-counter class. This identifies the displayed free-budget update. -/
theorem layer_counter_matrix_unplaced_population_count (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old)
    (project : Nat × Nat → I) (matrix : LayerCounterDegreeMatrix cones frees plan selected.val old regimes)
    (supported : layerCounterDegreeMatrixCoefficient cones frees plan selected.val old regimes matrix ≠ 0) :
    layerCounterMatrixPopulation cones frees plan selected.val old regimes project matrix
      ((.unplaced, false), project (0, 0)) =
        selectionSize frees.elements (fun f => plan.position (.inr f) = 0 ∧ plan.ret ≠ some f) -
          selectionSize frees.elements (fun f => selected.val (.inr f) ∧ plan.ret ≠ some f) := by
  obtain ⟨cells, named, nonzero⟩ :=
    layer_supported_counter_matrix_realization cones frees plan selected.val old regimes matrix supported
  have count := layer_counter_matrix_population_actual cones frees plan selected old regimes project cells
    ((.unplaced, false), project (0, 0))
  rw [named] at count
  rw [← count]
  have masks : (fun f => layerFreeCohortValueTag (layerSelectionSuccessor plan selected)
      (fun g => project ((layerCurrentDegreeValues cones frees plan selected regimes old cells).degree g,
        (layerCurrentDegreeValues cones frees plan selected regimes old cells).returnShots g)) f =
          ((.unplaced, false), project (0, 0))) =
      (fun f => plan.position (.inr f) = 0 ∧ ¬ selected.val (.inr f) ∧ plan.ret ≠ some f) := by
    funext f
    exact propext (layer_supported_unplaced_class_iff cones frees plan selected regimes old valid project cells nonzero f)
  change (subtypeListing frees _).elements.length = _
  rw [masks, selection_size_listing]
  have remainingMask : (fun f => ¬ selected.val (.inr f) ∧ (plan.position (.inr f) = 0 ∧ plan.ret ≠ some f)) =
      (fun f => plan.position (.inr f) = 0 ∧ ¬ selected.val (.inr f) ∧ plan.ret ≠ some f) := by
    funext f
    apply propext
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  have selectedMask : (fun f => selected.val (.inr f) ∧ (plan.position (.inr f) = 0 ∧ plan.ret ≠ some f)) =
      (fun f => selected.val (.inr f) ∧ plan.ret ≠ some f) := by
    funext f
    apply propext
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, selected.property.1 (.inr f) h.1, h.2⟩⟩
  have partition := selection_size_test_partition frees.elements
    (fun f => plan.position (.inr f) = 0 ∧ plan.ret ≠ some f) (fun f => selected.val (.inr f))
  rw [remainingMask, selectedMask] at partition
  omega

end ReducibleFlow.Formal

