module
public import LayerPlainProductionActiveMatrices

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

/-- The inner transition enumerates four physical source fibers and
fills every empty/idle/virtual row deterministically. Child lookup and
absolute key shifts are unchanged. -/
noncomputable def layerPlainActiveNumericalContinuation [DecidableEq F] (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) : Int :=
  ((layerPlainProductionActiveRowsListing summary (layerPlainRawPopulation frees plan selected.val old)).elements.map
    (fun rows => layerPlainPrunedNumericalTerm cones frees layers plan selected old summary key chosen selectionMatch
      (layerPlainProductionActiveRowsExtend summary (layerPlainRawPopulation frees plan selected.val old) rows))).sum

theorem layer_plain_active_numerical_continuation_eq [DecidableEq F] (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old)
    (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) :
    layerPlainPrunedNumericalContinuation cones frees layers plan selected old summary key chosen selectionMatch =
      layerPlainActiveNumericalContinuation cones frees layers plan selected old summary key chosen selectionMatch := by
  exact layer_plain_active_rows_sum summary (layerPlainRawPopulation frees plan selected.val old)
    (layer_plain_actual_source_population_guard frees plan selected old valid)
    (layerPlainPrunedNumericalTerm cones frees layers plan selected old summary key chosen selectionMatch)

/-- The original fixed-alphabet raw matrix sum, including arbitrary
signed weights depending jointly on all rows, has the four-source form. -/
theorem layer_plain_raw_active_weighted_sum (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old)
    (summary : LayerPlainRegimeSummary)
    (value : LayerPlainRawMatrix frees plan selected.val old → Int) :
    ((layerPlainRawMatrixListing frees plan selected.val old).elements.map (fun matrix =>
      (layerPlainRawMatrixWeight frees plan selected.val old summary matrix : Int) * value matrix)).sum =
      ((layerPlainProductionActiveRowsListing summary
        (layerPlainRawPopulation frees plan selected.val old)).elements.map (fun rows =>
          (layerPlainProductionActiveRowsCoefficient summary
            (layerPlainRawPopulation frees plan selected.val old) rows : Int) *
            value (numericPopulationRowsMatrix (layerPlainRawPopulation frees plan selected.val old)
              layerOutgoingCellClasses (layerPlainPrunedMatrixExtend summary
                (layerPlainRawPopulation frees plan selected.val old)
                (layerPlainProductionActiveRowsExtend summary
                  (layerPlainRawPopulation frees plan selected.val old) rows))))).sum := by
  exact (layer_plain_raw_composition_weighted_sum frees plan selected.val old summary value).trans
    (layer_plain_composition_active_weighted_sum summary
      (layerPlainRawPopulation frees plan selected.val old)
      (layer_plain_actual_source_population_guard frees plan selected old valid)
      (fun rows => value (numericPopulationRowsMatrix
        (layerPlainRawPopulation frees plan selected.val old) layerOutgoingCellClasses rows)))

/-- The complete noninitial signed step uses the four-source loop, not
only a marginal coefficient identity. The fresh-picker multinomial,
signed packet coefficients and child-key restoration are all retained. -/
theorem layer_plain_signed_step_active_compositions [DecidableEq F]
    (cones : FiniteListing C) (frees : FiniteListing F) (layers : Nat)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (later : plan.depth ≠ 0)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) :
    layerFuturePlainSignedStep cones frees layers plan selected old key =
      ((numericPopulationRowListing (layerRegimeFreshListing frees plan selected).elements.length
        layerOutgoingCellClasses).elements.map (fun fresh =>
          (numericSequentialMultinomial (layerRegimeFreshListing frees plan selected).elements.length
            (numericPopulationParts (layerRegimeFreshListing frees plan selected).elements.length
              layerOutgoingCellClasses fresh).val : Int) *
            layerNumericPacketTransition
              (layerConePickerKindCount .plain (layerSelectedConeProfileKinds cones plan selected))
              (layerConePickerKindCount .single (layerSelectedConeProfileKinds cones plan selected))
              (layerConePickerKindCount .late (layerSelectedConeProfileKinds cones plan selected))
              (decide (0 < (layerSelectedReturnListing frees plan selected).elements.length))
              (fun code => (fresh.val code).val)
              (fun summary => layerPlainActiveNumericalContinuation cones frees layers plan selected old summary key
                chosen selectionMatch))).sum := by
  rw [layer_plain_signed_step_pruned_compositions cones frees layers plan selected later old key chosen selectionMatch]
  apply congrArg List.sum
  apply List.map_congr_left
  intro fresh _
  apply congrArg (fun transition => (numericSequentialMultinomial
    (layerRegimeFreshListing frees plan selected).elements.length
    (numericPopulationParts (layerRegimeFreshListing frees plan selected).elements.length
      layerOutgoingCellClasses fresh).val : Int) * transition)
  apply layer_numeric_packet_continuation_congr
  intro summary
  exact layer_plain_active_numerical_continuation_eq cones frees layers plan selected old valid summary key
    chosen selectionMatch

end ReducibleFlow.Formal

