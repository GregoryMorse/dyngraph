module
public import LayerPlainProductionCacheIncoming

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

theorem layer_plain_selected_return_source_tag (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan old) (f : F) :
    layerCurrentPlainClass plan selected.val old f = ((.unplaced, true), (false, true)) ↔
      selected.val (.inr f) ∧ plan.ret = some f := by
  constructor
  · intro tag
    have named := congrArg (fun tag : LayerPlainSourceTag => tag.fst.snd) tag
    have chosen := congrArg (fun tag : LayerPlainSourceTag => tag.snd.snd) tag
    change decide (plan.ret = some f) = true at named
    change decide (selected.val (.inr f)) = true at chosen
    exact ⟨of_decide_eq_true chosen, of_decide_eq_true named⟩
  · rintro ⟨chosen, named⟩
    have position := selected.property.1 (.inr f) chosen
    have cohort := (layer_placement_cohort_unplaced plan (.inr f)).mpr position
    have zero := (idle f (Or.inl position)).1
    simp [layerCurrentPlainClass, layerFreeCohortTag, layerDegreePositiveBit,
      cohort, chosen, named, zero]

theorem layer_plain_selected_return_source_count (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old) :
    layerPlainRawPopulation frees plan selected.val old ((.unplaced, true), (false, true)) =
      (layerSelectedReturnListing frees plan selected).elements.length := by
  change (subtypeListing frees (fun f =>
    layerCurrentPlainClass plan selected.val old f = ((.unplaced, true), (false, true)))).elements.length = _
  have predicates : (fun f => layerCurrentPlainClass plan selected.val old f =
      ((.unplaced, true), (false, true))) = (fun f => selected.val (.inr f) ∧ plan.ret = some f) :=
    funext (fun f => propext (layer_plain_selected_return_source_tag plan selected old idle f))
  rw [predicates]
  rfl

theorem layer_plain_selected_return_source_bit (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old) :
    decide (0 < layerPlainRawPopulation frees plan selected.val old ((.unplaced, true), (false, true))) =
      layerSelectionReturnBit plan selected.val := by
  rw [layer_plain_selected_return_source_count frees plan selected old idle,
    layer_plain_selected_return_present]

theorem layer_plain_selected_physical_source_count (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old) :
    layerPlainRawPopulation frees plan selected.val old ((.unplaced, false), (false, true)) =
      layerFreshSelectedCount frees plan selected.val :=
  (layer_plain_production_fresh_regime_count frees plan selected old idle).trans
    (layer_fresh_selected_count_regime frees plan selected).symm

/-- The same cache identity before specializing the free universe to
a numeric population index. Keeping this bridge polymorphic avoids
normalizing the full population-index cardinality in downstream proofs. -/
theorem layer_plain_literal_record_output_cache [DecidableEq F] (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan old) (summary : LayerPlainRegimeSummary)
    (matrix : LayerPlainRawMatrix frees plan selected.val old)
    (supported : layerPlainRawMatrixWeight frees plan selected.val old summary matrix ≠ 0)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn) :
    layerPlainProductionCacheData
      (layerPlainSupportedNumericalSuccessor frees plan selected old summary matrix supported chosen
        (fun c => (Iff.of_eq (congrFun (congrArg (fun parameter : LayerRawSelectionParameter C =>
          parameter.fst.fst) keyMatch) c)).symm)) =
      layerPlainProductionCacheNext (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old))
        chosen fresh
        (fun positive => layerPlainProductionClassLookup
          (layerPlainProductionClassList
            (layerPlainProductionOlderCounts (fun source cell => (matrix source cell).val))) positive)
        pickedReturn := by
  have conesMatch := congrArg (fun parameter : LayerRawSelectionParameter C => parameter.fst.fst) keyMatch
  have returnMatch := congrArg (fun parameter : LayerRawSelectionParameter C => parameter.fst.snd) keyMatch
  have freshMatch := congrArg (fun parameter : LayerRawSelectionParameter C => parameter.snd) keyMatch
  dsimp only [layerFreshSelectionKey, layerPlainProductionSelectionKey] at conesMatch returnMatch freshMatch
  have bits : ∀ c, chosen c = true ↔ selected.val (.inl c) :=
    fun c => (Iff.of_eq (congrFun conesMatch c)).symm
  have result := layer_plain_supported_successor_cache_exact frees plan selected old idle summary matrix supported chosen bits
  rw [layer_plain_selected_physical_source_count frees plan selected old idle,
    layer_plain_selected_return_source_bit frees plan selected old idle, freshMatch, returnMatch] at result
  have lookup : (fun positive => layerPlainProductionClassLookup
      (layerPlainProductionClassList
        (layerPlainProductionOlderCounts (fun source cell => (matrix source cell).val))) positive) =
      layerPlainProductionOlderCounts (fun source cell => (matrix source cell).val) :=
    funext (fun positive => layer_plain_production_class_lookup _ positive)
  rw [lookup]
  exact result


/-- On every supported outgoing matrix, the child's cache depends only
on the numeric record and merged class list. No labeled row representative
appears in the right-hand transition. -/
theorem layer_plain_supported_record_output_cache (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations)
    (selected : LayerNextSelection (layerPlainCountPlan state)) (summary : LayerPlainRegimeSummary)
    (matrix : LayerPlainRawMatrix (layerPlainCountFreeListing state) (layerPlainCountPlan state)
      selected.val (layerPlainCountValues state))
    (supported : layerPlainRawMatrixWeight (layerPlainCountFreeListing state) (layerPlainCountPlan state)
      selected.val (layerPlainCountValues state) summary matrix ≠ 0)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey (layerPlainCountFreeListing state) (layerPlainCountPlan state) selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn) :
    layerPlainProductionCacheData
      (layerPlainSupportedNumericalSuccessor (layerPlainCountFreeListing state) (layerPlainCountPlan state)
        selected (layerPlainCountValues state) summary matrix supported chosen
        (fun c => (Iff.of_eq (congrFun (congrArg (fun parameter : LayerRawSelectionParameter C =>
          parameter.fst.fst) keyMatch) c)).symm)) =
      layerPlainProductionCacheNext (layerPlainProductionCacheData state) chosen fresh
        (fun positive => layerPlainProductionClassLookup
          (layerPlainProductionClassList
            (layerPlainProductionOlderCounts (fun source cell => (matrix source cell).val))) positive)
        pickedReturn := by
  have conesMatch := congrArg (fun parameter : LayerRawSelectionParameter C => parameter.fst.fst) keyMatch
  have returnMatch := congrArg (fun parameter : LayerRawSelectionParameter C => parameter.fst.snd) keyMatch
  have freshMatch := congrArg (fun parameter : LayerRawSelectionParameter C => parameter.snd) keyMatch
  dsimp only [layerFreshSelectionKey, layerPlainProductionSelectionKey] at conesMatch returnMatch freshMatch
  have bits : ∀ c, chosen c = true ↔ selected.val (.inl c) :=
    fun c => (Iff.of_eq (congrFun conesMatch c)).symm
  have idle := layer_plain_count_guard_idle_invariant state guard
  have result := layer_plain_supported_successor_cache_exact (layerPlainCountFreeListing state)
    (layerPlainCountPlan state) selected (layerPlainCountValues state) idle summary matrix supported chosen bits
  rw [layer_plain_selected_physical_source_count _ _ _ _ idle,
    layer_plain_selected_return_source_bit _ _ _ _ idle,
    layer_plain_count_state_roundtrip, freshMatch, returnMatch] at result
  have lookup : (fun positive => layerPlainProductionClassLookup
      (layerPlainProductionClassList
        (layerPlainProductionOlderCounts (fun source cell => (matrix source cell).val))) positive) =
      layerPlainProductionOlderCounts (fun source cell => (matrix source cell).val) :=
    funext (fun positive => layer_plain_production_class_lookup _ positive)
  rw [lookup]
  exact result

end ReducibleFlow.Formal

