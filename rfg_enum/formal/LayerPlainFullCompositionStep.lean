module
public import LayerPlainCompositionCompiler
public import LayerNumericClassPacketStep

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

/-- Both incoming fresh populations and outgoing source-class matrices
use only valid weak-composition rows and production binomial weights.
The arbitrary continuation is explicit; this does not assert a completed
memoized evaluator or discard its global-state obligations. -/
def layerNumericPlainFullCompositionStep (freshTotal plain single late : Nat)
    (returnPresent : Bool) (populations : LayerPlainSourceTag → Nat)
    (value : LayerPlainRegimeSummary →
      NumericPopulationMatrix populations (Bool × Bool) → Int) : Int :=
  ((numericPopulationRowListing freshTotal layerOutgoingCellClasses).elements.map (fun fresh =>
    (numericSequentialMultinomial freshTotal
      (numericPopulationParts freshTotal layerOutgoingCellClasses fresh).val : Int) *
      layerNumericPacketTransition plain single late returnPresent (fun code => (fresh.val code).val)
        (fun summary => ((layerPlainCompositionRowsListing populations).elements.map (fun rows =>
          (layerNumericPlainCompositionCoefficient summary populations rows : Int) *
            value summary (numericPopulationRowsMatrix populations layerOutgoingCellClasses rows))).sum))).sum

theorem layer_plain_fresh_composition_coefficient [DecidableEq F]
    (fresh : FiniteListing F) (row : NumericPopulationRow fresh.elements.length layerOutgoingCellClasses) :
    colorPopulationVectorCoefficient fresh layerOutgoingCellClasses row.val =
      numericSequentialMultinomial fresh.elements.length
        (numericPopulationParts fresh.elements.length layerOutgoingCellClasses row).val := by
  rw [color_population_vector_coefficient_numeric]
  have exactRow := numeric_composition_population_weight fresh.elements.length layerOutgoingCellClasses
    (numericPopulationParts fresh.elements.length layerOutgoingCellClasses row)
  rw [numeric_population_parts_inverse] at exactRow
  exact exactRow

/-- Exact whole noninitial plain step, with no invalid fresh vectors or
invalid source-matrix rows in the numerical enumeration. -/
theorem layer_plain_signed_step_full_compositions [DecidableEq F]
    (cones : FiniteListing C) (frees : FiniteListing F) (layers : Nat)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (later : plan.depth ≠ 0)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerFuturePlainSignedStep cones frees layers plan selected old key =
      layerNumericPlainFullCompositionStep
        (layerRegimeFreshListing frees plan selected).elements.length
        (layerConePickerKindCount .plain (layerSelectedConeProfileKinds cones plan selected))
        (layerConePickerKindCount .single (layerSelectedConeProfileKinds cones plan selected))
        (layerConePickerKindCount .late (layerSelectedConeProfileKinds cones plan selected))
        (decide (0 < (layerSelectedReturnListing frees plan selected).elements.length))
        (layerPlainRawPopulation frees plan selected.val old)
        (fun summary => layerPlainRawCanonicalFuture cones frees layers plan selected old summary key) := by
  classical
  rw [layer_plain_signed_step_numeric_packets cones frees layers plan selected later old key]
  let fresh := layerRegimeFreshListing frees plan selected
  let incoming := fun counts : NumericPopulationVector fresh.elements.length (Bool × Bool) =>
    layerNumericPacketTransition
      (layerConePickerKindCount .plain (layerSelectedConeProfileKinds cones plan selected))
      (layerConePickerKindCount .single (layerSelectedConeProfileKinds cones plan selected))
      (layerConePickerKindCount .late (layerSelectedConeProfileKinds cones plan selected))
      (decide (0 < (layerSelectedReturnListing frees plan selected).elements.length))
      (fun code => (counts code).val)
      (fun summary => layerPlainSummaryCellFutureSum cones frees layers plan selected summary old key)
  have restricted := numeric_population_row_supported_sum fresh.elements.length layerOutgoingCellClasses
    (colorPopulationVectorListing fresh layerOutgoingCellClasses)
    (fun counts => (colorPopulationVectorCoefficient fresh layerOutgoingCellClasses counts : Int) * incoming counts) (by
      intro counts wrong
      rw [color_population_vector_coefficient_numeric,
        numeric_color_population_wrong_total _ _ _ wrong, Int.natCast_zero, Int.zero_mul])
  refine restricted.trans ?_
  unfold layerNumericPlainFullCompositionStep
  apply congrArg List.sum
  apply List.map_congr_left
  intro row _
  rw [layer_plain_fresh_composition_coefficient]
  apply congrArg (fun transition => (numericSequentialMultinomial fresh.elements.length
    (numericPopulationParts fresh.elements.length layerOutgoingCellClasses row).val : Int) * transition)
  apply layer_numeric_packet_continuation_congr
  intro summary
  exact layer_plain_summary_composition_future_sum cones frees layers plan selected old summary key

end ReducibleFlow.Formal


