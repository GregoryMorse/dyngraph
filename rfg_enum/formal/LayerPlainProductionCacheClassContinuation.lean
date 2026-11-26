module
public import LayerPlainProductionClassTransition

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

open Classical

/-- The joint placed-physical class compiler, followed by the reference
child output lookup. This is cache-only apart from the semantic future
specification, which will be replaced by the terminating recurrence. -/
noncomputable def layerPlainProductionCacheClassContinuation [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn)
    (layers : Nat) (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool) : Int :=
  weightedTableObservation (layerPlainProductionBothCacheTable cache summary) (fun outcome =>
    layerPlainProductionClassOutputSpec cones focus acyclic cache valid
      chosen fresh pickedReturn legal layers summary outcome key)

theorem layer_plain_nat_coefficient_value_congr (firstWeight secondWeight : Nat)
    (firstValue secondValue : Int) (weights : firstWeight = secondWeight)
    (values : firstValue = secondValue) :
    (firstWeight : Int) * firstValue = (secondWeight : Int) * secondValue := by
  cases weights
  cases values
  rfl


/-- The actual four-source continuation equals the cache-only class
compiler with exact key restoration, including all zero-weight rows. -/
theorem layer_plain_active_cache_class_continuation [DecidableEq C]
    (cones : FiniteListing C) (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) (occupied : LayerPlainCountOccupied state)
    (selected : LayerNextSelection (layerPlainCountPlan state)) (summary : LayerPlainRegimeSummary)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey (layerPlainCountFreeListing state) (layerPlainCountPlan state) selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn) (layers : Nat) (key : Nat × Nat × Bool) :
    layerPlainActiveNumericalContinuation cones (layerPlainCountFreeListing state) layers
      (layerPlainCountPlan state) selected (layerPlainCountValues state) summary key chosen
      (fun c => (Iff.of_eq (congrFun (congrArg (fun parameter : LayerRawSelectionParameter C =>
        parameter.fst.fst) keyMatch) c)).symm) =
      layerPlainProductionCacheClassContinuation cones state.focus state.acyclic
        (layerPlainProductionCacheData state) (layer_plain_actual_cache_valid state guard occupied)
        chosen fresh pickedReturn
        (layer_plain_initial_selection_key_legal cones state guard selected chosen fresh pickedReturn keyMatch)
        layers summary key := by
  have conesMatch := congrArg (fun parameter : LayerRawSelectionParameter C => parameter.fst.fst) keyMatch
  dsimp only [layerFreshSelectionKey, layerPlainProductionSelectionKey] at conesMatch
  have bits : ∀ c, chosen c = true ↔ selected.val (.inl c) :=
    fun c => (Iff.of_eq (congrFun conesMatch c)).symm
  let idle := layer_plain_count_guard_idle_invariant state guard
  let populations := layerPlainRawPopulation (layerPlainCountFreeListing state)
    (layerPlainCountPlan state) selected.val (layerPlainCountValues state)
  have reconstructedGuard : LayerNumericPlainPopulationGuard
      (layerPlainCountStateOfPlan (layerPlainCountFreeListing state)
        (layerPlainCountPlan state) (layerPlainCountValues state)).populations := by
    rw [layer_plain_count_state_roundtrip]
    exact guard
  let observe := fun outcome : LayerPlainProductionClassKey =>
    layerPlainProductionClassOutputSpec cones state.focus state.acyclic
      (layerPlainProductionCacheData state) (layer_plain_actual_cache_valid state guard occupied)
      chosen fresh pickedReturn
      (layer_plain_initial_selection_key_legal cones state guard selected chosen fresh pickedReturn keyMatch)
      layers summary outcome key
  have compiled := layer_plain_actual_active_both_observation (layerPlainCountFreeListing state)
    (layerPlainCountPlan state) selected (layerPlainCountValues state) idle reconstructedGuard summary observe
  have cacheSame := congrArg layerPlainProductionCacheData (layer_plain_count_state_roundtrip state)
  refine Eq.trans ?_ (compiled.trans (congrArg (fun cache =>
    weightedTableObservation (layerPlainProductionBothCacheTable cache summary) observe) cacheSame))
  unfold layerPlainActiveNumericalContinuation
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows _
  have coefficient :
      layerPlainPrunedMatrixCoefficient summary populations
        (layerPlainProductionActiveRowsExtend summary populations rows) =
      layerPlainProductionActiveRowsCoefficient summary populations rows := by
    rw [layer_plain_pruned_matrix_active_coefficient summary populations
      (layer_plain_actual_source_population_guard _ _ _ _ idle),
      layer_plain_active_rows_restrict_extend]
  dsimp only [layerPlainPrunedNumericalTerm]
  split
  next nonzero =>
    apply layer_plain_nat_coefficient_value_congr _ _ _ _ coefficient
    exact layer_plain_supported_matrix_cache_class_lookup cones state guard occupied selected summary
      (numericPopulationRowsMatrix populations layerOutgoingCellClasses
        (layerPlainPrunedMatrixExtend summary populations
          (layerPlainProductionActiveRowsExtend summary populations rows)))
      (layer_plain_pruned_nonzero_raw_support _ _ _ _ summary
        (layerPlainProductionActiveRowsExtend summary populations rows) nonzero)
      chosen fresh pickedReturn keyMatch layers key
  next outside =>
    have zero : layerPlainPrunedMatrixCoefficient summary populations
        (layerPlainProductionActiveRowsExtend summary populations rows) = 0 :=
      Classical.byContradiction (fun different => outside different)
    have activeZero : layerPlainProductionActiveRowsCoefficient summary populations rows = 0 :=
      coefficient.symm.trans zero
    rw [activeZero, Int.natCast_zero, Int.zero_mul]

/-- All noninitial incoming and outgoing loops are cache-only.
Only their child continuation remains the semantic specification. -/
theorem layer_plain_noninitial_signed_cache_lookup [DecidableEq C]
    (cones : FiniteListing C) (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) (occupied : LayerPlainCountOccupied state)
    (later : state.depth ≠ 0) (selected : LayerNextSelection (layerPlainCountPlan state))
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey (layerPlainCountFreeListing state) (layerPlainCountPlan state) selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn) (layers : Nat) (key : Nat × Nat × Bool) :
    layerFuturePlainSignedStep cones (layerPlainCountFreeListing state) layers (layerPlainCountPlan state)
      selected (layerPlainCountValues state) key =
      layerPlainProductionCacheIncoming cones state.focus (layerPlainProductionCacheData state)
        chosen fresh pickedReturn (fun summary =>
          layerPlainProductionCacheClassContinuation cones state.focus state.acyclic
            (layerPlainProductionCacheData state) (layer_plain_actual_cache_valid state guard occupied)
            chosen fresh pickedReturn
            (layer_plain_initial_selection_key_legal cones state guard selected chosen fresh pickedReturn keyMatch)
            layers summary key) := by
  rw [layer_plain_noninitial_cache_incoming cones state guard later selected
    chosen fresh pickedReturn keyMatch layers key]
  apply layer_plain_cache_incoming_congr
  intro summary
  exact layer_plain_active_cache_class_continuation cones state guard occupied selected summary
    chosen fresh pickedReturn keyMatch layers key

end ReducibleFlow.Formal

