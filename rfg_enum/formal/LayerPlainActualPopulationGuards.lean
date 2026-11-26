module
public import LayerPlainNumericPopulationGuards
public import LayerPlainSupportedNumericalSuccessor
public import LayerSupportedDegreeCells
public import LayerFreshSourceClasses

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v z
variable {C : Type u} {F : Type} {A : Type v} {B : Type z}

theorem finite_tag_positive_fiber_witness (domain : FiniteListing A) (tag : A → B) (target : B)
    (positive : 0 < (tagFiberListing domain tag target).elements.length) :
    ∃ a, tag a = target := by
  let fiber := tagFiberListing domain tag target
  change 0 < fiber.elements.length at positive
  cases entries : fiber.elements with
  | nil => simp only [entries, List.length_nil] at positive; omega
  | cons first rest => exact ⟨first.val, first.property⟩

/-- The numerical source guards are consequences of the actual selection
and idle-source invariant; they are not extra feasibility assumptions. -/
theorem layer_plain_actual_source_population_guard (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old) :
    LayerNumericPlainSourceGuard (layerPlainRawPopulation frees plan selected.val old) := by
  classical
  constructor
  · intro tag positive chosen
    obtain ⟨f, same⟩ := finite_tag_positive_fiber_witness frees
      (layerCurrentPlainClass plan selected.val old) tag positive
    have chosenBit := congrArg (fun t : LayerPlainSourceTag => t.snd.snd) same
    change decide (selected.val (.inr f)) = tag.snd.snd at chosenBit
    rw [chosen] at chosenBit
    have selectedF := of_decide_eq_true chosenBit
    have zero := selected.property.1 (.inr f) selectedF
    have cohort := congrArg (fun t : LayerPlainSourceTag => t.fst.fst) same
    change layerPlacementCohort plan (.inr f) = tag.fst.fst at cohort
    exact cohort.symm.trans ((layer_placement_cohort_unplaced plan (.inr f)).mpr zero)
  · intro tag positive idle
    obtain ⟨f, same⟩ := finite_tag_positive_fiber_witness frees
      (layerCurrentPlainClass plan selected.val old) tag positive
    have actualIdle : plan.position (.inr f) = 0 ∨ plan.ret = some f := by
      rcases idle with unplaced | virtual
      · have cohort := congrArg (fun t : LayerPlainSourceTag => t.fst.fst) same
        change layerPlacementCohort plan (.inr f) = tag.fst.fst at cohort
        exact Or.inl ((layer_placement_cohort_unplaced plan (.inr f)).mp (cohort.trans unplaced))
      · have marker := congrArg (fun t : LayerPlainSourceTag => t.fst.snd) same
        change decide (plan.ret = some f) = tag.fst.snd at marker
        rw [virtual] at marker
        exact Or.inr (of_decide_eq_true marker)
    have before := (valid f actualIdle).1
    have bit := congrArg (fun t : LayerPlainSourceTag => t.snd.fst) same
    change layerDegreePositiveBit (old.degree f) = tag.snd.fst at bit
    rw [before] at bit
    exact bit.symm

theorem layer_plain_prefix_nonemitting_degree_zero (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan) (f : F)
    (idle : layerPlacementCohort plan (.inr f) = .unplaced ∨
      layerPlacementCohort plan (.inr f) = .previous ∨ plan.ret = some f) :
    layerPrefixFreeDegree cones frees plan history f = 0 := by
  apply (selection_size_zero_iff_absent _ _).mpr
  intro target hit
  rcases idle with unplaced | previous | virtual
  · exact layer_prefix_unplaced_free_no_edge plan history f
      ((layer_placement_cohort_unplaced plan (.inr f)).mp unplaced) target hit.2
  · exact layer_prefix_newest_free_no_edge plan history f
      ((layer_placement_cohort_previous plan (.inr f)).mp previous).2 target hit.2
  · exact layer_prefix_return_free_no_edge plan history f virtual target hit.2

theorem layer_plain_prefix_seed_idle_invariant (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan) :
    LayerIdleSourceCounterInvariant plan (layerPrefixPlainFutureSeed cones frees plan history) := by
  intro f idle
  constructor
  · apply layer_plain_prefix_nonemitting_degree_zero cones frees plan history f
    rcases idle with unplaced | virtual
    · exact Or.inl ((layer_placement_cohort_unplaced plan (.inr f)).mpr unplaced)
    · exact Or.inr (Or.inr virtual)
  · rfl

theorem layer_plain_prefix_seed_population_guard (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan) :
    LayerNumericPlainPopulationGuard
      (layerPlainCountStateOfPlan frees plan (layerPrefixPlainFutureSeed cones frees plan history)).populations := by
  classical
  intro tag positive idle
  obtain ⟨f, same⟩ := finite_tag_positive_fiber_witness frees
    (layerFreeCohortValueTag plan (fun f =>
      layerDegreePositiveBit ((layerPrefixPlainFutureSeed cones frees plan history).degree f))) tag positive
  have actualIdle : layerPlacementCohort plan (.inr f) = .unplaced ∨
      layerPlacementCohort plan (.inr f) = .previous ∨ plan.ret = some f := by
    have cohort := congrArg (fun t : LayerPlainMergedSourceTag => t.fst.fst) same
    change layerPlacementCohort plan (.inr f) = tag.fst.fst at cohort
    rcases idle with unplaced | previous | virtual
    · exact Or.inl (cohort.trans unplaced)
    · exact Or.inr (Or.inl (cohort.trans previous))
    · have marker := congrArg (fun t : LayerPlainMergedSourceTag => t.fst.snd) same
      change decide (plan.ret = some f) = tag.fst.snd at marker
      rw [virtual] at marker
      exact Or.inr (Or.inr (of_decide_eq_true marker))
  have zero := layer_plain_prefix_nonemitting_degree_zero cones frees plan history f actualIdle
  have bit := congrArg Prod.snd same
  change layerDegreePositiveBit (layerPrefixFreeDegree cones frees plan history f) = tag.snd at bit
  rw [zero] at bit
  exact bit.symm

/-- This holds for every supported numerical branch before signed
cancellation, without requiring that it already be an accepted graph. -/
theorem layer_plain_raw_successor_population_guard [DecidableEq F] (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old)
    (summary : LayerPlainRegimeSummary) (matrix : LayerPlainRawMatrix frees plan selected.val old)
    (supported : layerPlainRawMatrixWeight frees plan selected.val old summary matrix ≠ 0) :
    LayerNumericPlainPopulationGuard (layerPlainRawCountSuccessor frees plan selected old summary matrix).populations := by
  have guard := layer_numeric_plain_successor_population_guard summary
    (layerPlainRawPopulation frees plan selected.val old) (fun source cell => (matrix source cell).val)
    (layer_plain_actual_source_population_guard frees plan selected old valid) supported
  intro tag positive idle
  have populations := layer_plain_raw_count_successor_population frees plan selected old summary matrix supported tag
  rw [populations] at positive
  exact guard tag positive idle

theorem layer_plain_supported_numerical_population_guard [DecidableEq F] (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old)
    (summary : LayerPlainRegimeSummary) (matrix : LayerPlainRawMatrix frees plan selected.val old)
    (supported : layerPlainRawMatrixWeight frees plan selected.val old summary matrix ≠ 0)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) :
    LayerNumericPlainPopulationGuard
      (layerPlainSupportedNumericalSuccessor frees plan selected old summary matrix supported chosen selectionMatch).populations := by
  rw [layer_plain_supported_numerical_successor_eq frees plan selected old summary matrix supported chosen selectionMatch]
  exact layer_plain_raw_successor_population_guard frees plan selected old valid summary matrix supported

end ReducibleFlow.Formal


