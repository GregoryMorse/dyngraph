module
public import LayerRefinedProductionOutputShift
public import LayerNumericPacketTransition

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

/-- Fresh population branch for an arbitrary continuation on all six
incoming summary coordinates. Cone and virtual-return signs stay separate. -/
noncomputable def layerSignedSummaryFreshPacketBranch (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (counts : LayerFreshPacketCounts) (continuation : LayerPlainRegimeSummary → Int) : Int :=
  (((layerSelectedConePickerListing cones plan selected).elements.map
      (fun c => layerIncomingRegimeSign (base ⟨.inl c.val, c.property⟩))).prod *
    (AlternatingSign (layerFreshPacketPinned counts) *
      ((layerSelectedReturnListing frees plan selected).elements.map
        (fun r => layerIncomingRegimeSign (base ⟨.inr r.val, r.property.1⟩))).prod)) *
  continuation (layerPlainPacketSummary (layerFreshConePacketKey cones plan selected base) counts
    (layerPlainReturnPicker plan selected.val base layerRegimePreviousOpen)
    (layerPlainReturnPicker plan selected.val base layerRegimeOlderOpen)
    (layerSelectedReturnDirectPacket frees plan selected base))

theorem layer_signed_summary_fresh_packet_realization (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (codes : LayerRegimeFreshVertex plan selected → Bool × Bool)
    (continuation : LayerPlainRegimeSummary → Int) :
    layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val)
        (layerFreshRegimes plan selected base codes) *
      continuation (layerPlainRegimeSummary cones frees plan selected
        (layerFreshRegimes plan selected base codes)) =
    layerSignedSummaryFreshPacketBranch cones frees plan selected base
      (layerFreshPacketCounts (layerRegimeFreshListing frees plan selected) codes) continuation := by
  rw [layer_fresh_plain_packet_summary_exact, layer_fresh_regime_packet_sign]
  rfl

/-- Every fresh assignment is grouped by its exact four populations,
with its complete signed continuation retained. -/
theorem layer_signed_summary_fresh_population_sum (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (continuation : LayerPlainRegimeSummary → Int) :
    ((generalPiListing (layerRegimeFreshListing frees plan selected)
      (fun _ => productListing boolListing boolListing)).elements.map (fun codes =>
        layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val)
            (layerFreshRegimes plan selected base codes) *
          continuation (layerPlainRegimeSummary cones frees plan selected
            (layerFreshRegimes plan selected base codes)))).sum =
    ((colorPopulationVectorListing (layerRegimeFreshListing frees plan selected)
      (productListing boolListing boolListing)).elements.map (fun counts =>
        (colorPopulationVectorCoefficient (layerRegimeFreshListing frees plan selected)
          (productListing boolListing boolListing) counts : Int) *
        layerSignedSummaryFreshPacketBranch cones frees plan selected base
          (fun code => (counts code).val) continuation)).sum := by
  have replaced := congrArg List.sum (List.map_congr_left
    (l := (generalPiListing (layerRegimeFreshListing frees plan selected)
      (fun _ => productListing boolListing boolListing)).elements)
    (fun codes _ => layer_signed_summary_fresh_packet_realization cones frees plan selected
      base codes continuation))
  exact replaced.trans (color_population_vector_weighted_grouping
    (layerRegimeFreshListing frees plan selected) (productListing boolListing boolListing)
    (fun counts => layerSignedSummaryFreshPacketBranch cones frees plan selected base
      (fun code => (counts code).val) continuation))

def layerSignedSummaryTwoPacketValue (fresh : LayerFreshPacketCounts)
    (cone ret : LayerConePickerKey) (continuation : LayerPlainRegimeSummary → Int) : Int :=
  AlternatingSign (layerFreshPacketPinned fresh) *
    continuation (layerPlainPacketSummary cone fresh
      (layerReturnPacketPrevious ret) (layerReturnPacketOlder ret) ret.snd.snd)

theorem layer_signed_summary_assembled_packet_value (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (pair : LayerSelectedConeRegimes plan selected × LayerSelectedReturnRegimes plan selected)
    (counts : LayerFreshPacketCounts) (continuation : LayerPlainRegimeSummary → Int) :
    layerSignedSummaryFreshPacketBranch cones frees plan selected
      (layerNonFreshBase plan selected (layerNonFreshPacketAssemble plan selected pair))
      counts continuation =
    layerRegimeAssignmentSign (layerSelectedConePickerListing cones plan selected) pair.fst.val *
      (layerRegimeAssignmentSign (layerSelectedReturnListing frees plan selected) pair.snd.val *
        layerSignedSummaryTwoPacketValue counts
          (layerConePickerAssignmentKey (layerSelectedConePickerListing cones plan selected).elements pair.fst.val)
          (layerConePickerAssignmentKey (layerSelectedReturnListing frees plan selected).elements pair.snd.val)
          continuation) := by
  unfold layerSignedSummaryFreshPacketBranch layerSignedSummaryTwoPacketValue
  rw [← layer_base_return_packet_previous, ← layer_base_return_packet_older,
    ← layer_base_return_packet_direct]
  simp only [layerFreshConePacketKey, layerBaseReturnPacketKey,
    layer_non_fresh_packet_base_cone, layer_non_fresh_packet_base_return, layerRegimeAssignmentSign]
  rw [Int.mul_assoc, Int.mul_assoc]
  apply congrArg (fun value => ((layerSelectedConePickerListing cones plan selected).elements.map
    (fun c => layerIncomingRegimeSign (pair.fst.val c))).prod * value)
  exact Int.mul_left_comm _ _ _

/-- The fixed cone and virtual-return assignments are the complete
numerical packet table for every summary continuation. -/
theorem layer_signed_summary_fixed_numeric_packets (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (later : plan.depth ≠ 0) (counts : LayerFreshPacketCounts)
    (continuation : LayerPlainRegimeSummary → Int) :
    ((layerNonFreshEnabledAssignmentListing cones frees plan selected).elements.map (fun fixed =>
      layerSignedSummaryFreshPacketBranch cones frees plan selected
        (layerNonFreshBase plan selected fixed) counts continuation)).sum =
    layerNumericPacketTransition
      (layerConePickerKindCount .plain (layerSelectedConeProfileKinds cones plan selected))
      (layerConePickerKindCount .single (layerSelectedConeProfileKinds cones plan selected))
      (layerConePickerKindCount .late (layerSelectedConeProfileKinds cones plan selected))
      (decide (0 < (layerSelectedReturnListing frees plan selected).elements.length)) counts
      continuation := by
  rw [layer_non_fresh_packet_product_sum]
  have folded :
      ((layerEnabledRegimeAssignmentListing (layerSelectedConePickerListing cones plan selected)
        (layerSelectedConePickerProfiles plan selected)).elements.map (fun cone =>
          ((layerEnabledRegimeAssignmentListing (layerSelectedReturnListing frees plan selected)
            (layerSelectedReturnPickerProfiles plan selected)).elements.map (fun ret =>
              layerSignedSummaryFreshPacketBranch cones frees plan selected
                (layerNonFreshBase plan selected (layerNonFreshPacketAssemble plan selected (cone, ret)))
                counts continuation)).sum)).sum =
      weightedTableObservation (layerConePickerFold (layerSelectedConeProfileKinds cones plan selected))
        (fun cone => weightedTableObservation
          (layerReturnPickerTable (decide (0 < (layerSelectedReturnListing frees plan selected).elements.length)))
          (fun ret => layerSignedSummaryTwoPacketValue counts cone ret continuation)) := by
    calc
      _ = ((layerEnabledRegimeAssignmentListing (layerSelectedConePickerListing cones plan selected)
          (layerSelectedConePickerProfiles plan selected)).elements.map (fun cone =>
            layerRegimeAssignmentSign (layerSelectedConePickerListing cones plan selected) cone.val *
              weightedTableObservation
                (layerReturnPickerTable (decide (0 < (layerSelectedReturnListing frees plan selected).elements.length)))
                (fun ret => layerSignedSummaryTwoPacketValue counts
                  (layerConePickerAssignmentKey (layerSelectedConePickerListing cones plan selected).elements cone.val)
                  ret continuation))).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro cone _
        have terms := congrArg List.sum (List.map_congr_left
          (l := (layerEnabledRegimeAssignmentListing (layerSelectedReturnListing frees plan selected)
            (layerSelectedReturnPickerProfiles plan selected)).elements)
          (fun ret _ => layer_signed_summary_assembled_packet_value cones frees plan selected
            (cone, ret) counts continuation))
        refine terms.trans ?_
        dsimp only
        rw [sum_map_mul_left_integer]
        apply congrArg (fun value => layerRegimeAssignmentSign
          (layerSelectedConePickerListing cones plan selected) cone.val * value)
        exact layer_selected_return_picker_product frees plan selected later
          (fun ret => layerSignedSummaryTwoPacketValue counts
            (layerConePickerAssignmentKey (layerSelectedConePickerListing cones plan selected).elements cone.val)
            ret continuation)
      _ = _ := layer_next_selected_cone_picker_product cones plan selected later
        (fun cone => weightedTableObservation
          (layerReturnPickerTable (decide (0 < (layerSelectedReturnListing frees plan selected).elements.length)))
          (fun ret => layerSignedSummaryTwoPacketValue counts cone ret continuation))
  refine folded.trans ?_
  exact layer_cone_picker_group_counts_exact (layerSelectedConeProfileKinds cones plan selected)
    (fun cone => weightedTableObservation
      (layerReturnPickerTable (decide (0 < (layerSelectedReturnListing frees plan selected).elements.length)))
      (fun ret => layerSignedSummaryTwoPacketValue counts cone ret continuation))

/-- Complete signed incoming aggregation for an arbitrary joint
summary continuation. Every fresh multinomial and signed packet is retained. -/
theorem layer_signed_summary_incoming_numeric_packets (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (later : plan.depth ≠ 0) (continuation : LayerPlainRegimeSummary → Int) :
    ((layerEnabledRegimeAssignmentListing (layerNextTargetListing cones frees selected.val)
      (LayerNextProfiles plan selected.val)).elements.map (fun regimes =>
        layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes.val *
          continuation (layerPlainRegimeSummary cones frees plan selected regimes.val))).sum =
    ((colorPopulationVectorListing (layerRegimeFreshListing frees plan selected)
      (productListing boolListing boolListing)).elements.map (fun counts =>
        (colorPopulationVectorCoefficient (layerRegimeFreshListing frees plan selected)
          (productListing boolListing boolListing) counts : Int) *
        layerNumericPacketTransition
          (layerConePickerKindCount .plain (layerSelectedConeProfileKinds cones plan selected))
          (layerConePickerKindCount .single (layerSelectedConeProfileKinds cones plan selected))
          (layerConePickerKindCount .late (layerSelectedConeProfileKinds cones plan selected))
          (decide (0 < (layerSelectedReturnListing frees plan selected).elements.length))
          (fun code => (counts code).val) continuation)).sum := by
  have split := layer_next_enabled_regime_product_sum cones frees plan selected later
    (fun regimes => layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes *
      continuation (layerPlainRegimeSummary cones frees plan selected regimes))
  refine split.trans ?_
  calc
    _ = ((layerNonFreshEnabledAssignmentListing cones frees plan selected).elements.map (fun fixed =>
        ((colorPopulationVectorListing (layerRegimeFreshListing frees plan selected)
          (productListing boolListing boolListing)).elements.map (fun counts =>
            (colorPopulationVectorCoefficient (layerRegimeFreshListing frees plan selected)
              (productListing boolListing boolListing) counts : Int) *
            layerSignedSummaryFreshPacketBranch cones frees plan selected
              (layerNonFreshBase plan selected fixed) (fun code => (counts code).val)
              continuation)).sum)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro fixed _
      exact layer_signed_summary_fresh_population_sum cones frees plan selected
        (layerNonFreshBase plan selected fixed) continuation
    _ = _ := by
      rw [sum_map_exchange_integer]
      apply congrArg List.sum
      apply List.map_congr_left
      intro counts _
      rw [sum_map_mul_left_integer]
      apply congrArg (fun value => (colorPopulationVectorCoefficient
        (layerRegimeFreshListing frees plan selected) (productListing boolListing boolListing)
        counts : Int) * value)
      exact layer_signed_summary_fixed_numeric_packets cones frees plan selected later
        (fun code => (counts code).val) continuation

end ReducibleFlow.Formal

