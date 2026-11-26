module
public import LayerPlainSupportedNumericalSuccessor
public import LayerPlainCountCompositionStep

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

theorem layer_plain_composition_nonzero_raw_support (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary)
    (rows : NumericPopulationMatrixRows (layerPlainRawPopulation frees plan selected.val old) layerOutgoingCellClasses)
    (nonzero : layerNumericPlainCompositionCoefficient summary
      (layerPlainRawPopulation frees plan selected.val old) rows ≠ 0) :
    layerPlainRawMatrixWeight frees plan selected.val old summary
      (numericPopulationRowsMatrix (layerPlainRawPopulation frees plan selected.val old)
        layerOutgoingCellClasses rows) ≠ 0 := by
  change layerNumericPlainRawMatrixWeight summary (layerPlainRawPopulation frees plan selected.val old)
    (fun tag cell => ((rows tag).val cell).val) ≠ 0
  rw [← layer_numeric_plain_composition_coefficient_exact]
  exact nonzero

/-- A zero coefficient is discarded without constructing or demanding
a successor. The nonzero branch computes numerical successor data and
uses the already proved support guards only as erased proofs. -/
noncomputable def layerPlainNumericalCompositionTerm [DecidableEq F] (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c))
    (rows : NumericPopulationMatrixRows (layerPlainRawPopulation frees plan selected.val old) layerOutgoingCellClasses) : Int :=
  if nonzero : layerNumericPlainCompositionCoefficient summary
      (layerPlainRawPopulation frees plan selected.val old) rows ≠ 0 then
    (layerNumericPlainCompositionCoefficient summary
      (layerPlainRawPopulation frees plan selected.val old) rows : Int) *
      weightedTableLookup (layerPlainCountShiftedTable cones layers
        (layerPlainSupportedNumericalSuccessor frees plan selected old summary
          (numericPopulationRowsMatrix (layerPlainRawPopulation frees plan selected.val old)
            layerOutgoingCellClasses rows)
          (layer_plain_composition_nonzero_raw_support frees plan selected old summary rows nonzero)
          chosen selectionMatch)
        (layerPlainKeyShift (layerTrackedPlainKey frees old)
          (summary.direct, layerNumericPlainRawReturnIncrement (fun source cell => ((rows source).val cell).val),
            layerDegreePositiveBit summary.returnDirect))) key
  else 0

theorem layer_plain_numerical_composition_term_eq [DecidableEq F] (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c))
    (rows : NumericPopulationMatrixRows (layerPlainRawPopulation frees plan selected.val old) layerOutgoingCellClasses) :
    layerPlainNumericalCompositionTerm cones frees layers plan selected old summary key chosen selectionMatch rows =
      (layerNumericPlainCompositionCoefficient summary (layerPlainRawPopulation frees plan selected.val old) rows : Int) *
      weightedTableLookup (layerPlainCountShiftedTable cones layers
        (layerPlainRawCountSuccessor frees plan selected old summary
          (numericPopulationRowsMatrix (layerPlainRawPopulation frees plan selected.val old)
            layerOutgoingCellClasses rows))
        (layerPlainKeyShift (layerTrackedPlainKey frees old)
          (summary.direct, layerNumericPlainRawReturnIncrement (fun source cell => ((rows source).val cell).val),
            layerDegreePositiveBit summary.returnDirect))) key := by
  classical
  unfold layerPlainNumericalCompositionTerm
  by_cases nonzero : layerNumericPlainCompositionCoefficient summary
      (layerPlainRawPopulation frees plan selected.val old) rows ≠ 0
  · rw [dif_pos nonzero]
    rw [layer_plain_supported_numerical_successor_eq frees plan selected old summary
      (numericPopulationRowsMatrix (layerPlainRawPopulation frees plan selected.val old) layerOutgoingCellClasses rows)
      (layer_plain_composition_nonzero_raw_support frees plan selected old summary rows nonzero) chosen selectionMatch]
  · have zero : layerNumericPlainCompositionCoefficient summary
        (layerPlainRawPopulation frees plan selected.val old) rows = 0 :=
      Classical.byContradiction (fun different => nonzero different)
    rw [dif_neg nonzero, zero, Int.natCast_zero, Int.zero_mul]

noncomputable def layerPlainNumericalCompositionContinuation [DecidableEq F] (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) : Int :=
  ((layerPlainCompositionRowsListing (layerPlainRawPopulation frees plan selected.val old)).elements.map
    (layerPlainNumericalCompositionTerm cones frees layers plan selected old summary key chosen selectionMatch)).sum

theorem layer_plain_numerical_composition_continuation_eq [DecidableEq F] (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) :
    layerPlainNumericalCompositionContinuation cones frees layers plan selected old summary key chosen selectionMatch =
      layerPlainCountCompositionContinuation cones frees layers plan selected old summary key := by
  unfold layerPlainNumericalCompositionContinuation layerPlainCountCompositionContinuation
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows _
  exact layer_plain_numerical_composition_term_eq cones frees layers plan selected old summary key chosen selectionMatch rows

theorem layer_plain_summary_numerical_composition_sum [DecidableEq F] (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) :
    layerPlainSummaryCellFutureSum cones frees layers plan selected summary old key =
      layerPlainNumericalCompositionContinuation cones frees layers plan selected old summary key chosen selectionMatch := by
  rw [layer_plain_numerical_composition_continuation_eq]
  exact layer_plain_summary_count_continuation cones frees layers plan selected old summary key

/-- Whole noninitial plain step, including both valid-composition loops
and supported direct numerical successors. This does not identify the
production cone-mask cache or the refined evaluator. -/
theorem layer_plain_signed_step_numerical_compositions [DecidableEq F]
    (cones : FiniteListing C) (frees : FiniteListing F) (layers : Nat)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (later : plan.depth ≠ 0)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool)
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
              (fun summary => layerPlainNumericalCompositionContinuation cones frees layers plan selected old summary key
                chosen selectionMatch))).sum := by
  rw [layer_plain_signed_step_count_compositions cones frees layers plan selected later old key]
  apply congrArg List.sum
  apply List.map_congr_left
  intro fresh _
  apply congrArg (fun transition => (numericSequentialMultinomial
    (layerRegimeFreshListing frees plan selected).elements.length
    (numericPopulationParts (layerRegimeFreshListing frees plan selected).elements.length
      layerOutgoingCellClasses fresh).val : Int) * transition)
  apply layer_numeric_packet_continuation_congr
  intro summary
  exact (layer_plain_numerical_composition_continuation_eq cones frees layers plan selected old summary key
    chosen selectionMatch).symm

end ReducibleFlow.Formal

