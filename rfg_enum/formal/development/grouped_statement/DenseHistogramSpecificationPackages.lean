module
/- Whole four-clause equivalence, including arbitrary native callbacks. -/
public import DenseHistogramSpecificationModels
public import DenseHistogramNativeLookup

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u

private theorem dense_spec_smaller_native (h : DenseHistogramSpecification.{u})
    {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) width
    (cache : LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus width cache)
    (first second : RefinedRawLookup C)
    (same : ∀ child (childValid : LayerRefinedProductionCacheValid cones focus width child),
      layerRefinedProductionCacheRemaining cones child<layerRefinedProductionCacheRemaining cones cache →
      ∀ key histogram, first child key histogram=second child key histogram) key histogram :
    populationSharedRefinedStep cones focus width cache first key histogram=
      populationSharedRefinedStep cones focus width cache second key histogram := by
  rw [←dense_refined_step_native_lift cones focus width cache valid first key histogram,
    ←dense_refined_step_native_lift cones focus width cache valid second key histogram]
  apply h.smaller cones focus width _ (dense_refined_encode_valid cones focus width cache valid)
  intro child childValid smaller leaf full
  apply same (denseBudgetDecode cones width child) (dense_budget_decode_valid cones focus width child childValid)
  simpa only [dense_budget_remaining,dense_refined_remaining_encode] using smaller

/-- Every original clause is recovered in both directions. The converse
smaller-state law transports arbitrary sparse-cache callbacks through exact
budget decoding, not through an assumption that they factor through a histogram. -/
theorem dense_histogram_specification_iff : DenseHistogramSpecification.{u} ↔
    PopulationSharedRefinedSpecification.{u} := by
  constructor
  · intro h
    constructor
    · intro C inst cones focus acyclic width cache valid key histogram
      have result := h.recurrence cones focus acyclic width _
        (dense_refined_encode_valid cones focus width cache valid) key histogram
      rw [dense_refined_value_encode cones focus width cache valid,
        dense_terminal_value_native cones focus width cache valid,
        dense_refined_step_encode cones focus width cache valid] at result
      have callbacks := dense_spec_smaller_native h cones focus width cache valid
        (fun child => denseRefinedValue cones focus width (denseRefinedEncode child))
        (populationSharedRefinedValue cones focus width)
        (by
          intro child childValid _ leaf full
          exact dense_refined_value_encode cones focus width child childValid leaf full) key histogram
      rw [callbacks] at result
      exact result
    · intro C inst cones focus acyclic width fuel cache valid key histogram enough
      have result := h.fuel cones focus acyclic width fuel _
        (dense_refined_encode_valid cones focus width cache valid) key histogram
        (by simpa only [dense_refined_remaining_encode] using enough)
      simpa only [dense_refined_fuel_encode cones focus width fuel cache valid,
        dense_refined_value_encode cones focus width cache valid] using result
    · exact dense_spec_smaller_native h
    · intro C F inst cones frees forest allowed ret key histogram
      exact (dense_refined_root_native cones frees forest allowed ret key histogram).symm.trans
        (h.root cones frees forest allowed ret key histogram)
  · intro h
    constructor
    · intro C inst cones focus acyclic width cache valid key histogram
      obtain ⟨native,nativeValid,same⟩ := (dense_refined_valid_realization cones focus width cache).mp valid
      subst cache
      rw [dense_refined_value_encode cones focus width native nativeValid,
        dense_terminal_value_native cones focus width native nativeValid,
        dense_refined_step_encode cones focus width native nativeValid]
      have callbacks := h.smaller cones focus width native nativeValid
        (fun child => denseRefinedValue cones focus width (denseRefinedEncode child))
        (populationSharedRefinedValue cones focus width)
        (by
          intro child childValid _ leaf full
          exact dense_refined_value_encode cones focus width child childValid leaf full) key histogram
      rw [callbacks]
      exact h.recurrence cones focus acyclic width native nativeValid key histogram
    · intro C inst cones focus acyclic width fuel cache valid key histogram enough
      obtain ⟨native,nativeValid,same⟩ := (dense_refined_valid_realization cones focus width cache).mp valid
      subst cache
      rw [dense_refined_remaining_encode] at enough
      rw [dense_refined_fuel_encode cones focus width fuel native nativeValid,
        dense_refined_value_encode cones focus width native nativeValid]
      exact h.fuel cones focus acyclic width fuel native nativeValid key histogram enough
    · intro C inst cones focus width cache valid first second same key histogram
      obtain ⟨native,nativeValid,encoded⟩ := (dense_refined_valid_realization cones focus width cache).mp valid
      subst cache
      rw [dense_refined_step_encode cones focus width native nativeValid,
        dense_refined_step_encode cones focus width native nativeValid]
      apply h.smaller cones focus width native nativeValid
      intro child childValid smaller leaf full
      apply same (denseRefinedEncode child) (dense_refined_encode_valid cones focus width child childValid)
      simpa only [dense_refined_remaining_encode] using smaller
    · intro C F inst cones frees forest allowed ret key histogram
      exact (dense_refined_root_native cones frees forest allowed ret key histogram).trans
        (h.root cones frees forest allowed ret key histogram)

theorem dense_histogram_package : DenseHistogramSpecification.{u} :=
  dense_histogram_specification_iff.mpr population_shared_refined_package

end ReducibleFlow.Statement
