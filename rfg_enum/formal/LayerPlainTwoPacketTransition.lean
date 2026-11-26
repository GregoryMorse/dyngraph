module
public import LayerReturnPickerConvolution

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- An arbitrary-packet value with every cone and virtual-return
coordinate already replaced by numerical statistics. The source-cell
continuation is intentionally still the literal labeled specification. -/
noncomputable def layerPlainTwoPacketValue (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) (fresh : LayerFreshPacketCounts)
    (cone ret : LayerConePickerKey) : Int :=
  AlternatingSign (layerFreshPacketPinned fresh) *
    layerPlainSummaryCellFutureSum cones frees layers plan selected
      (layerPlainPacketSummary cone fresh (layerReturnPacketPrevious ret) (layerReturnPacketOlder ret) ret.snd.snd)
      old key

theorem layer_plain_fresh_two_packet_value (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) (counts : LayerFreshPacketCounts) :
    layerPlainFreshPacketBranch cones frees layers plan selected base old key counts =
      ((layerSelectedConePickerListing cones plan selected).elements.map
        (fun c => layerIncomingRegimeSign (base ⟨.inl c.val, c.property⟩))).prod *
      (((layerSelectedReturnListing frees plan selected).elements.map
        (fun r => layerIncomingRegimeSign (base ⟨.inr r.val, r.property.1⟩))).prod *
        layerPlainTwoPacketValue cones frees layers plan selected old key counts
          (layerFreshConePacketKey cones plan selected base) (layerBaseReturnPacketKey frees plan selected base)) := by
  unfold layerPlainFreshPacketBranch layerPlainTwoPacketValue
  rw [layer_base_return_packet_previous, layer_base_return_packet_older, layer_base_return_packet_direct]
  rw [Int.mul_assoc, Int.mul_assoc]
  apply congrArg (fun value => ((layerSelectedConePickerListing cones plan selected).elements.map
    (fun c => layerIncomingRegimeSign (base ⟨.inl c.val, c.property⟩))).prod * value)
  exact Int.mul_left_comm _ _ _

theorem layer_plain_assembled_two_packet_value (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (pair : LayerSelectedConeRegimes plan selected × LayerSelectedReturnRegimes plan selected)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) (counts : LayerFreshPacketCounts) :
    layerPlainFreshPacketBranch cones frees layers plan selected
      (layerNonFreshBase plan selected (layerNonFreshPacketAssemble plan selected pair)) old key counts =
      layerRegimeAssignmentSign (layerSelectedConePickerListing cones plan selected) pair.fst.val *
      (layerRegimeAssignmentSign (layerSelectedReturnListing frees plan selected) pair.snd.val *
        layerPlainTwoPacketValue cones frees layers plan selected old key counts
          (layerConePickerAssignmentKey (layerSelectedConePickerListing cones plan selected).elements pair.fst.val)
          (layerConePickerAssignmentKey (layerSelectedReturnListing frees plan selected).elements pair.snd.val)) := by
  rw [layer_plain_fresh_two_packet_value]
  simp only [layerFreshConePacketKey, layerBaseReturnPacketKey, layer_non_fresh_packet_base_cone,
    layer_non_fresh_packet_base_return, layerRegimeAssignmentSign]

/-- The entire enabled physical-cone and virtual-return sum is the
compact cone convolution observed against the explicit return table. -/
theorem layer_plain_fixed_two_packet_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (later : plan.depth ≠ 0)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) (counts : LayerFreshPacketCounts) :
    ((layerNonFreshEnabledAssignmentListing cones frees plan selected).elements.map (fun fixed =>
      layerPlainFreshPacketBranch cones frees layers plan selected (layerNonFreshBase plan selected fixed)
        old key counts)).sum =
      weightedTableObservation
        (layerConePickerFold ((layerSelectedConePickerListing cones plan selected).elements.map
          (fun c => layerConePickerKind (layerSelectedConePickerProfiles plan selected c))))
        (fun cone => weightedTableObservation
          (layerReturnPickerTable (decide (0 < (layerSelectedReturnListing frees plan selected).elements.length)))
          (fun ret => layerPlainTwoPacketValue cones frees layers plan selected old key counts cone ret)) := by
  rw [layer_non_fresh_packet_product_sum]
  calc
    _ = ((layerEnabledRegimeAssignmentListing (layerSelectedConePickerListing cones plan selected)
        (layerSelectedConePickerProfiles plan selected)).elements.map (fun cone =>
          layerRegimeAssignmentSign (layerSelectedConePickerListing cones plan selected) cone.val *
            weightedTableObservation
              (layerReturnPickerTable (decide (0 < (layerSelectedReturnListing frees plan selected).elements.length)))
              (fun ret => layerPlainTwoPacketValue cones frees layers plan selected old key counts
                (layerConePickerAssignmentKey (layerSelectedConePickerListing cones plan selected).elements cone.val)
                ret))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro cone _
      calc
        _ = ((layerEnabledRegimeAssignmentListing (layerSelectedReturnListing frees plan selected)
            (layerSelectedReturnPickerProfiles plan selected)).elements.map (fun ret =>
              layerRegimeAssignmentSign (layerSelectedConePickerListing cones plan selected) cone.val *
                (layerRegimeAssignmentSign (layerSelectedReturnListing frees plan selected) ret.val *
                  layerPlainTwoPacketValue cones frees layers plan selected old key counts
                    (layerConePickerAssignmentKey (layerSelectedConePickerListing cones plan selected).elements cone.val)
                    (layerConePickerAssignmentKey (layerSelectedReturnListing frees plan selected).elements ret.val)))).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro ret _
          exact layer_plain_assembled_two_packet_value cones frees layers plan selected (cone, ret) old key counts
        _ = _ := by
          rw [sum_map_mul_left_integer]
          apply congrArg (fun value => layerRegimeAssignmentSign
            (layerSelectedConePickerListing cones plan selected) cone.val * value)
          exact layer_selected_return_picker_product frees plan selected later _
    _ = _ := layer_next_selected_cone_picker_product cones plan selected later
      (fun cone => weightedTableObservation
        (layerReturnPickerTable (decide (0 < (layerSelectedReturnListing frees plan selected).elements.length)))
        (fun ret => layerPlainTwoPacketValue cones frees layers plan selected old key counts cone ret))

/-- The full noninitial signed transition uses fresh multinomial counts,
the actual compact cone table, and the separate zero-or-one return table.
No fixed-regime or fresh-code representative remains in these sums. -/
theorem layer_plain_signed_step_two_packets (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (later : plan.depth ≠ 0)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerFuturePlainSignedStep cones frees layers plan selected old key =
      ((colorPopulationVectorListing (layerRegimeFreshListing frees plan selected)
        (productListing boolListing boolListing)).elements.map (fun counts =>
          (colorPopulationVectorCoefficient (layerRegimeFreshListing frees plan selected)
            (productListing boolListing boolListing) counts : Int) *
          weightedTableObservation
            (layerConePickerFold ((layerSelectedConePickerListing cones plan selected).elements.map
              (fun c => layerConePickerKind (layerSelectedConePickerProfiles plan selected c))))
            (fun cone => weightedTableObservation
              (layerReturnPickerTable (decide (0 < (layerSelectedReturnListing frees plan selected).elements.length)))
              (fun ret => layerPlainTwoPacketValue cones frees layers plan selected old key
                (fun code => (counts code).val) cone ret)))).sum := by
  rw [layer_plain_signed_step_enabled_branches]
  have split := layer_next_enabled_regime_product_sum cones frees plan selected later
    (fun regimes => layerPlainRegimeBranch cones frees layers plan selected regimes old key)
  refine split.trans ?_
  calc
    _ = ((layerNonFreshEnabledAssignmentListing cones frees plan selected).elements.map (fun fixed =>
        ((colorPopulationVectorListing (layerRegimeFreshListing frees plan selected)
          (productListing boolListing boolListing)).elements.map (fun counts =>
            (colorPopulationVectorCoefficient (layerRegimeFreshListing frees plan selected)
              (productListing boolListing boolListing) counts : Int) *
              layerPlainFreshPacketBranch cones frees layers plan selected (layerNonFreshBase plan selected fixed)
                old key (fun code => (counts code).val))).sum)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro fixed _
      exact layer_plain_fresh_packet_population_sum cones frees layers plan selected
        (layerNonFreshBase plan selected fixed) (layer_non_fresh_base_enabled plan selected fixed later)
        later old key
    _ = _ := by
      rw [sum_map_exchange_integer]
      apply congrArg List.sum
      apply List.map_congr_left
      intro counts _
      rw [sum_map_mul_left_integer]
      apply congrArg (fun value => (colorPopulationVectorCoefficient
        (layerRegimeFreshListing frees plan selected) (productListing boolListing boolListing) counts : Int) * value)
      exact layer_plain_fixed_two_packet_sum cones frees layers plan selected later old key (fun code => (counts code).val)

end ReducibleFlow.Formal

