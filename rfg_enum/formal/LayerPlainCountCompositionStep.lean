module
public import LayerPlainCountMatrixContinuation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

noncomputable def layerPlainCountCompositionContinuation [DecidableEq F] (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool) : Int :=
  ((layerPlainCompositionRowsListing (layerPlainRawPopulation frees plan selected.val old)).elements.map
    (fun rows => (layerNumericPlainCompositionCoefficient summary
      (layerPlainRawPopulation frees plan selected.val old) rows : Int) *
      weightedTableLookup (layerPlainCountShiftedTable cones layers
        (layerPlainRawCountSuccessor frees plan selected old summary
          (numericPopulationRowsMatrix (layerPlainRawPopulation frees plan selected.val old)
            layerOutgoingCellClasses rows))
        (layerPlainKeyShift (layerTrackedPlainKey frees old)
          (summary.direct, layerNumericPlainRawReturnIncrement (fun source cell => ((rows source).val cell).val),
            layerDegreePositiveBit summary.returnDirect))) key)).sum

theorem layer_plain_summary_count_continuation [DecidableEq F] (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool) :
    layerPlainSummaryCellFutureSum cones frees layers plan selected summary old key =
      layerPlainCountCompositionContinuation cones frees layers plan selected old summary key :=
  layer_plain_summary_count_composition_sum cones frees layers plan selected old summary key

/-- Both composition loops and the entire canonical numerical free-count
continuation, with exact absolute output restoration. Boundary cases,
the direct matrix-only successor algorithm and memoized evaluator are
not hidden in this identity and still require their own proofs. -/
theorem layer_plain_signed_step_count_compositions [DecidableEq F]
    (cones : FiniteListing C) (frees : FiniteListing F) (layers : Nat)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (later : plan.depth ≠ 0)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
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
              (fun summary => layerPlainCountCompositionContinuation cones frees layers plan selected old summary key))).sum := by
  rw [layer_plain_signed_step_full_compositions cones frees layers plan selected later old key]
  unfold layerNumericPlainFullCompositionStep
  apply congrArg List.sum
  apply List.map_congr_left
  intro fresh _
  apply congrArg (fun transition => (numericSequentialMultinomial
    (layerRegimeFreshListing frees plan selected).elements.length
    (numericPopulationParts (layerRegimeFreshListing frees plan selected).elements.length
      layerOutgoingCellClasses fresh).val : Int) * transition)
  apply layer_numeric_packet_continuation_congr
  intro summary
  exact (layer_plain_summary_composition_future_sum cones frees layers plan selected old summary key).symm.trans
    (layer_plain_summary_count_continuation cones frees layers plan selected old summary key)

end ReducibleFlow.Formal


