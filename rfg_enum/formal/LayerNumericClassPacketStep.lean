module
public import LayerPlainCanonicalMatrixSupport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

theorem layer_numeric_packet_continuation_congr (plain single late : Nat)
    (returnPresent : Bool) (fresh : LayerFreshPacketCounts)
    (first second : LayerPlainRegimeSummary → Int) (same : ∀ summary, first summary = second summary) :
    layerNumericPacketTransition plain single late returnPresent fresh first =
      layerNumericPacketTransition plain single late returnPresent fresh second := by
  rw [funext same]

/-- Full incoming and outgoing plain-step aggregation. Incoming regimes
use three cone-profile counts and one return bit; outgoing cells use
arithmetic multinomials and explicit row allocations. This is not yet
the final count-only memoized evaluator. -/
theorem layer_plain_signed_step_numeric_class_packets [DecidableEq F]
    (cones : FiniteListing C) (frees : FiniteListing F) (layers : Nat)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (later : plan.depth ≠ 0)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerFuturePlainSignedStep cones frees layers plan selected old key =
      ((colorPopulationVectorListing (layerRegimeFreshListing frees plan selected)
        (productListing boolListing boolListing)).elements.map (fun counts =>
          (colorPopulationVectorCoefficient (layerRegimeFreshListing frees plan selected)
            (productListing boolListing boolListing) counts : Int) *
          layerNumericPacketTransition
            (layerConePickerKindCount .plain (layerSelectedConeProfileKinds cones plan selected))
            (layerConePickerKindCount .single (layerSelectedConeProfileKinds cones plan selected))
            (layerConePickerKindCount .late (layerSelectedConeProfileKinds cones plan selected))
            (decide (0 < (layerSelectedReturnListing frees plan selected).elements.length))
            (fun code => (counts code).val)
            (fun summary => layerPlainCanonicalMatrixSum cones frees layers plan selected old summary key))).sum := by
  rw [layer_plain_signed_step_numeric_packets cones frees layers plan selected later old key]
  apply congrArg List.sum
  apply List.map_congr_left
  intro counts _
  apply congrArg (fun value => (colorPopulationVectorCoefficient
    (layerRegimeFreshListing frees plan selected) (productListing boolListing boolListing) counts : Int) * value)
  apply layer_numeric_packet_continuation_congr
  intro summary
  exact layer_plain_summary_canonical_matrix_sum cones frees layers plan selected old summary key

end ReducibleFlow.Formal


