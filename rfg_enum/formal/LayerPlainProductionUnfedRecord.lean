module
public import LayerPlainProductionExactLookup
public import LayerPlainProductionUnfed

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- In a later layer without previous physical sources, every selected
target must be a cone with a forced predecessor in the previous layer.
The optional return is virtual and does not supply that coverage. -/
def layerPlainProductionUnfedRecordCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRawRecord cache) : Bool :=
  decide (record.snd.val = 0) && !record.fst.snd &&
    cones.elements.all (fun c => !record.fst.fst c ||
      layerPlainProductionForcedPreviousCheck cones focus cache c)

/-- The exact production shortcut; first layers and layers with a
previous physical source remain unrestricted. -/
def layerPlainProductionFedRecordCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRawRecord cache) : Bool :=
  layerPlainProductionCacheFirstCheck cones cache ||
    decide (0 < cache.previousPhysical) ||
    layerPlainProductionUnfedRecordCheck cones focus cache record

theorem layer_plain_fed_record_check_cache_congr [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (first second : LayerPlainProductionCacheData C)
    (same : first = second) (record : LayerPlainProductionRecord cones focus first) :
    layerPlainProductionFedRecordCheck cones focus second
      ((layerPlainProductionRecordCacheLabels cones focus first second same).forward record).val =
      layerPlainProductionFedRecordCheck cones focus first record.val := by
  cases same
  rfl

theorem layer_plain_unfed_record_check_iff [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRawRecord cache) :
    layerPlainProductionUnfedRecordCheck cones focus cache record = true ↔
      record.snd.val = 0 ∧ record.fst.snd = false ∧
        ∀ c, record.fst.fst c = true →
          layerPlainProductionForcedPreviousCheck cones focus cache c = true := by
  simp only [layerPlainProductionUnfedRecordCheck, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', layer_plain_production_all_true, Bool.or_eq_true]
  constructor
  · rintro ⟨⟨fresh, ret⟩, forced⟩
    refine ⟨fresh, ret, ?_⟩
    intro c chosen
    rcases forced c with absent | previous
    · exact False.elim (by rw [chosen] at absent; contradiction)
    · exact previous
  · rintro ⟨fresh, ret, forced⟩
    refine ⟨⟨fresh, ret⟩, ?_⟩
    intro c
    cases chosen : record.fst.fst c with
    | false => exact Or.inl rfl
    | true => exact Or.inr (forced c chosen)

open Classical

attribute [local irreducible] numericPopulationTotal

theorem layer_plain_unfed_selection_record_check [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C)
    (record : LayerPlainProductionRecord cones state.focus (layerPlainProductionCacheData state))
    (selected : LayerNextSelection (layerPlainCountPlan state))
    (keyMatch : layerFreshSelectionKey (layerPlainCountFreeListing state) (layerPlainCountPlan state) selected =
      layerPlainProductionSelectionKey record.val.fst.fst record.val.snd.val record.val.fst.snd)
    (unfed : LayerPlainUnfedSelection state selected.val) :
    layerPlainProductionUnfedRecordCheck cones state.focus (layerPlainProductionCacheData state) record.val = true := by
  have conesMatch := congrArg (fun key : LayerRawSelectionParameter C => key.fst.fst) keyMatch
  have returnMatch := congrArg (fun key : LayerRawSelectionParameter C => key.fst.snd) keyMatch
  have freshMatch := congrArg (fun key : LayerRawSelectionParameter C => key.snd) keyMatch
  change layerFreshSelectedCount (layerPlainCountFreeListing state) (layerPlainCountPlan state) selected.val =
    record.val.snd.val at freshMatch
  change layerSelectionReturnBit (layerPlainCountPlan state) selected.val = record.val.fst.snd at returnMatch
  have freshZero : layerFreshSelectedCount (layerPlainCountFreeListing state)
      (layerPlainCountPlan state) selected.val = 0 := by
    rw [← layer_plain_selected_ordinary_free_count]
    simp [selectionSize, LayerRegimeFreshAllowed, unfed.1]
  have returnFalse : layerSelectionReturnBit (layerPlainCountPlan state) selected.val = false := by
    simp [layerSelectionReturnBit, unfed.1]
  apply (layer_plain_unfed_record_check_iff cones state.focus (layerPlainProductionCacheData state) record.val).mpr
  refine ⟨freshMatch.symm.trans freshZero, returnMatch.symm.trans returnFalse, ?_⟩
  intro c chosen
  have selectedCone : selected.val (.inl c) := by
    exact (Iff.of_eq (congrFun conesMatch c)).mpr chosen
  obtain ⟨a, edge, previous⟩ := unfed.2 c selectedCone
  simp only [layerPlainProductionForcedPreviousCheck, layer_plain_production_any_true,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨a, edge, ?_⟩
  change decide (layerPlainCountConeCohort state a = .previous) = true
  exact decide_eq_true previous

theorem layer_plain_unfed_record_signed_zero [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (occupied : LayerPlainCountOccupied state)
    (record : LayerPlainProductionRecord cones state.focus (layerPlainProductionCacheData state))
    (rejected : layerPlainProductionFedRecordCheck cones state.focus (layerPlainProductionCacheData state)
      record.val ≠ true)
    (layers : Nat) (key : Nat × Nat × Bool) :
    layerPlainProductionCacheRecordSpec cones state.focus state.acyclic (layerPlainProductionCacheData state)
      (layer_plain_actual_cache_valid state guard occupied) record layers key = 0 := by
  have checks : layerPlainProductionCacheFirstCheck cones (layerPlainProductionCacheData state) ≠ true ∧
      ¬ 0 < (layerPlainProductionCacheData state).previousPhysical ∧
      layerPlainProductionUnfedRecordCheck cones state.focus (layerPlainProductionCacheData state) record.val ≠ true := by
    simp only [Ne, layerPlainProductionFedRecordCheck, Bool.or_eq_true, decide_eq_true_eq,
      not_or] at rejected
    exact ⟨rejected.1.1, rejected.1.2, rejected.2⟩
  have nonfirst : ¬ LayerPlainProductionFirst state := fun first =>
    checks.1 ((layer_plain_cache_first_check_iff cones (layerPlainProductionCacheData state)).mpr
      ((layer_plain_actual_cache_first state guard).mpr first))
  have empty : layerPlainPhysicalCohortCount state .previous = 0 := by
    unfold layerPlainPhysicalCohortCount
    rw [layer_plain_guard_physical_previous_positive_zero state guard]
    change (layerPlainProductionCacheData state).previousPhysical + 0 = 0
    omega
  let selected := layerPlainCountRecordSample cones state guard record
  have keyMatch := layer_plain_count_record_sample_key cones state guard record
  have invalid : ¬ LayerPlainUnfedSelection state selected.val := fun unfed =>
    checks.2.2 (layer_plain_unfed_selection_record_check cones state record selected keyMatch unfed)
  rw [← layer_plain_count_record_sample_spec cones state guard occupied record layers key]
  exact layer_plain_production_unfed_signed_zero cones state guard occupied nonfirst empty selected invalid _

theorem layer_plain_unfed_cache_record_spec_zero [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (record : LayerPlainProductionRecord cones focus cache)
    (rejected : layerPlainProductionFedRecordCheck cones focus cache record.val ≠ true)
    (layers : Nat) (key : Nat × Nat × Bool) :
    layerPlainProductionCacheRecordSpec cones focus acyclic cache valid record layers key = 0 := by
  let state := layerPlainProductionCanonicalState cones focus acyclic cache valid
  have same := layer_plain_canonical_state_cache_exact cones focus acyclic cache valid
  let transported := (layerPlainProductionRecordCacheLabels cones focus cache
    (layerPlainProductionCacheData state) same.symm).forward record
  have rejectedActual : layerPlainProductionFedRecordCheck cones focus
      (layerPlainProductionCacheData state) transported.val ≠ true := by
    exact fun accepted => rejected
      ((layer_plain_fed_record_check_cache_congr cones focus cache
        (layerPlainProductionCacheData state) same.symm record).symm.trans accepted)
  have zero := layer_plain_unfed_record_signed_zero cones state
    (layer_plain_canonical_state_population_guard cones focus acyclic cache valid)
    (layer_plain_canonical_state_occupied cones focus acyclic cache valid)
    transported rejectedActual layers key
  exact (layer_plain_cache_record_spec_congr cones focus acyclic cache
    (layerPlainProductionCacheData state) valid
    (layer_plain_actual_cache_valid state
      (layer_plain_canonical_state_population_guard cones focus acyclic cache valid)
      (layer_plain_canonical_state_occupied cones focus acyclic cache valid))
    same.symm record layers key).symm.trans zero

end ReducibleFlow.Formal

