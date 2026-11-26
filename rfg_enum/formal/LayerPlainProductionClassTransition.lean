module
public import LayerPlainProductionSelectedSourceBits

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

open Classical

/-- Pure outgoing-class transition: merged Boolean physical classes
form the child cache; the return-shot total is a separate key increment. -/
def layerPlainProductionClassTransition (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (summary : LayerPlainRegimeSummary) (outcome : LayerPlainProductionClassKey) :
    LayerPlainProductionCacheData C × (Nat × Nat × Bool) :=
  (layerPlainProductionCacheNext cache chosen fresh
    (fun positive => layerPlainProductionClassLookup outcome.fst positive) pickedReturn,
    (summary.direct, outcome.snd, summary.returnDirect != 0))

theorem layer_plain_class_transition_offset (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (summary : LayerPlainRegimeSummary) (outcome : LayerPlainProductionClassKey) :
    (layerPlainProductionClassTransition cache chosen fresh pickedReturn summary outcome).snd =
      (summary.direct, outcome.snd, layerDegreePositiveBit summary.returnDirect) := by
  change (summary.direct, outcome.snd, summary.returnDirect != 0) = _
  apply congrArg (fun bit : Bool => (summary.direct, outcome.snd, bit))
  apply Bool.eq_iff_iff.mpr
  simp [layerDegreePositiveBit]

theorem layer_plain_class_transition_valid (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn)
    (summary : LayerPlainRegimeSummary) (outcome : LayerPlainProductionClassKey) :
    LayerPlainProductionCacheValid focus
      (layerPlainProductionClassTransition cache chosen fresh pickedReturn summary outcome).fst :=
  layer_plain_cache_next_valid focus cache valid chosen fresh
    (fun positive => layerPlainProductionClassLookup outcome.fst positive) pickedReturn legal

/-- Reference continuation for the pure class transition. Only the
child specification enumerates futures; the transition data are numeric. -/
noncomputable def layerPlainProductionClassOutputSpec [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn)
    (layers : Nat) (summary : LayerPlainRegimeSummary) (outcome : LayerPlainProductionClassKey)
    (key : Nat × Nat × Bool) : Int :=
  let transition := layerPlainProductionClassTransition cache chosen fresh pickedReturn summary outcome
  weightedTableLookup (layerPlainProductionCacheShiftedSpec cones focus acyclic transition.fst
    (layer_plain_class_transition_valid focus cache valid chosen fresh pickedReturn legal summary outcome)
    layers transition.snd) key

/-- Equal parent caches preserve the outgoing output specification. -/
theorem layer_plain_class_output_spec_congr [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (first second : LayerPlainProductionCacheData C)
    (firstValid : LayerPlainProductionCacheValid focus first)
    (secondValid : LayerPlainProductionCacheValid focus second)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (firstLegal : LayerPlainProductionSelectionSpec focus first chosen fresh pickedReturn)
    (secondLegal : LayerPlainProductionSelectionSpec focus second chosen fresh pickedReturn)
    (same : first = second) (layers : Nat) (summary : LayerPlainRegimeSummary)
    (outcome : LayerPlainProductionClassKey) (key : Nat × Nat × Bool) :
    layerPlainProductionClassOutputSpec cones focus acyclic first firstValid
      chosen fresh pickedReturn firstLegal layers summary outcome key =
    layerPlainProductionClassOutputSpec cones focus acyclic second secondValid
      chosen fresh pickedReturn secondLegal layers summary outcome key := by
  cases same
  rfl


/-- Exact complete keyed continuation on every supported matrix.
The parent counters are relative zero, so no historical output fields
survive into the numeric class transition. -/
theorem layer_plain_supported_literal_cache_class_lookup {F : Type} [DecidableEq C] [DecidableEq F]
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations)
    (occupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan old))
    (zeroKey : layerTrackedPlainKey frees old = (0, 0, false))
    (selected : LayerNextSelection plan) (summary : LayerPlainRegimeSummary)
    (matrix : LayerPlainRawMatrix frees plan selected.val old)
    (supported : layerPlainRawMatrixWeight frees plan selected.val old summary matrix ≠ 0)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected = layerPlainProductionSelectionKey chosen fresh pickedReturn)
    (legal : LayerPlainProductionSelectionSpec plan.focus
      (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)) chosen fresh pickedReturn)
    (layers : Nat) (key : Nat × Nat × Bool) :
    weightedTableLookup
      (layerPlainCountShiftedTable cones layers
        (layerPlainSupportedNumericalSuccessor frees plan selected old summary matrix supported chosen
          (fun c => (Iff.of_eq (congrFun (congrArg (fun parameter : LayerRawSelectionParameter C =>
            parameter.fst.fst) keyMatch) c)).symm))
        (layerPlainKeyShift (layerTrackedPlainKey frees old)
          (summary.direct, layerNumericPlainRawReturnIncrement (fun source cell => (matrix source cell).val),
            layerDegreePositiveBit summary.returnDirect))) key =
      layerPlainProductionClassOutputSpec cones plan.focus plan.acyclic
        (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old))
        (layer_plain_actual_cache_valid (layerPlainCountStateOfPlan frees plan old) guard occupied)
        chosen fresh pickedReturn legal layers summary
        (layerPlainProductionClassList
          (layerPlainProductionOlderCounts (fun source cell => (matrix source cell).val)),
          layerNumericPlainRawReturnIncrement (fun source cell => (matrix source cell).val)) key := by
  have conesMatch := congrArg (fun parameter : LayerRawSelectionParameter C => parameter.fst.fst) keyMatch
  dsimp only [layerFreshSelectionKey, layerPlainProductionSelectionKey] at conesMatch
  have bits : ∀ c, chosen c = true ↔ selected.val (.inl c) :=
    fun c => (Iff.of_eq (congrFun conesMatch c)).symm
  let before := layerPlainCountStateOfPlan frees plan old
  let child := layerPlainSupportedNumericalSuccessor frees plan selected old summary matrix supported chosen bits
  let childGuard := layer_plain_supported_numerical_population_guard frees plan selected old idle
    summary matrix supported chosen bits
  let childOccupied := layer_plain_supported_numerical_successor_occupied frees plan selected old
    summary matrix supported chosen bits
  let outcome : LayerPlainProductionClassKey :=
    (layerPlainProductionClassList (layerPlainProductionOlderCounts (fun source cell => (matrix source cell).val)),
      layerNumericPlainRawReturnIncrement (fun source cell => (matrix source cell).val))
  rw [zeroKey, layer_plain_key_shift_zero]
  change weightedTableLookup (layerPlainCountShiftedTable cones layers child
    (summary.direct, outcome.snd, layerDegreePositiveBit summary.returnDirect)) key = _
  refine (layer_plain_actual_cache_shifted_lookup cones child childGuard childOccupied layers
    (summary.direct, outcome.snd, layerDegreePositiveBit summary.returnDirect) key).trans ?_
  dsimp only [layerPlainProductionClassOutputSpec]
  rw [layer_plain_class_transition_offset]
  apply congrArg (fun table => weightedTableLookup table key)
  exact layer_plain_cache_shifted_spec_congr cones plan.focus plan.acyclic
    (layerPlainProductionCacheData child)
    (layerPlainProductionClassTransition (layerPlainProductionCacheData before)
      chosen fresh pickedReturn summary outcome).fst
    (layer_plain_actual_cache_valid child childGuard childOccupied)
    (layer_plain_class_transition_valid plan.focus (layerPlainProductionCacheData before)
      (layer_plain_actual_cache_valid before guard occupied) chosen fresh pickedReturn legal summary outcome)
    (layer_plain_literal_record_output_cache frees plan selected old idle summary matrix supported
      chosen fresh pickedReturn keyMatch) layers _

/- Use the proved roundtrip for cardinality transport; do not expand
the symbolic total into every source-population sum during elaboration. -/
attribute [local irreducible] numericPopulationTotal

theorem layer_plain_supported_matrix_cache_class_lookup [DecidableEq C]
    (cones : FiniteListing C) (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) (occupied : LayerPlainCountOccupied state)
    (selected : LayerNextSelection (layerPlainCountPlan state)) (summary : LayerPlainRegimeSummary)
    (matrix : LayerPlainRawMatrix (layerPlainCountFreeListing state) (layerPlainCountPlan state)
      selected.val (layerPlainCountValues state))
    (supported : layerPlainRawMatrixWeight (layerPlainCountFreeListing state) (layerPlainCountPlan state)
      selected.val (layerPlainCountValues state) summary matrix ≠ 0)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey (layerPlainCountFreeListing state) (layerPlainCountPlan state) selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn) (layers : Nat) (key : Nat × Nat × Bool) :
    weightedTableLookup
      (layerPlainCountShiftedTable cones layers
        (layerPlainSupportedNumericalSuccessor (layerPlainCountFreeListing state) (layerPlainCountPlan state)
          selected (layerPlainCountValues state) summary matrix supported chosen
          (fun c => (Iff.of_eq (congrFun (congrArg (fun parameter : LayerRawSelectionParameter C =>
            parameter.fst.fst) keyMatch) c)).symm))
        (layerPlainKeyShift (layerTrackedPlainKey (layerPlainCountFreeListing state) (layerPlainCountValues state))
          (summary.direct, layerNumericPlainRawReturnIncrement (fun source cell => (matrix source cell).val),
            layerDegreePositiveBit summary.returnDirect))) key =
      layerPlainProductionClassOutputSpec cones state.focus state.acyclic
        (layerPlainProductionCacheData state) (layer_plain_actual_cache_valid state guard occupied)
        chosen fresh pickedReturn
        (layer_plain_initial_selection_key_legal cones state guard selected chosen fresh pickedReturn keyMatch)
        layers summary
        (layerPlainProductionClassList
          (layerPlainProductionOlderCounts (fun source cell => (matrix source cell).val)),
          layerNumericPlainRawReturnIncrement (fun source cell => (matrix source cell).val)) key := by
  let before := layerPlainCountStateOfPlan (layerPlainCountFreeListing state)
    (layerPlainCountPlan state) (layerPlainCountValues state)
  have beforeGuard : LayerNumericPlainPopulationGuard before.populations := by
    dsimp only [before]
    rw [layer_plain_count_state_roundtrip state]
    exact guard
  have beforeOccupied : LayerPlainCountOccupied before := by
    dsimp only [before]
    rw [layer_plain_count_state_roundtrip state]
    exact occupied
  have legal : LayerPlainProductionSelectionSpec state.focus (layerPlainProductionCacheData before)
      chosen fresh pickedReturn := by
    dsimp only [before]
    rw [layer_plain_count_state_roundtrip state]
    exact layer_plain_initial_selection_key_legal cones state guard selected chosen fresh pickedReturn keyMatch
  have result := layer_plain_supported_literal_cache_class_lookup (C := C) (F := LayerPlainCountFree state) cones
    (layerPlainCountFreeListing state) (layerPlainCountPlan state) (layerPlainCountValues state)
    (layer_plain_count_guard_idle_invariant state guard) beforeGuard beforeOccupied
    (layer_plain_count_relative_key_zero state) selected summary matrix supported
    chosen fresh pickedReturn keyMatch legal layers key
  refine result.trans ?_
  exact layer_plain_class_output_spec_congr cones state.focus state.acyclic
    (layerPlainProductionCacheData before) (layerPlainProductionCacheData state)
    (layer_plain_actual_cache_valid before beforeGuard beforeOccupied)
    (layer_plain_actual_cache_valid state guard occupied) chosen fresh pickedReturn legal
    (layer_plain_initial_selection_key_legal cones state guard selected chosen fresh pickedReturn keyMatch)
    (congrArg layerPlainProductionCacheData (layer_plain_count_state_roundtrip state)) layers summary _ key

end ReducibleFlow.Formal

