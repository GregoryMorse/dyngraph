module
public import LayerPlainTwoPacketTransition

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- A fully numerical technology compiler for the incoming-regime part
of one layer. It takes three cone-profile counts, the selected-return
bit, four fresh populations, and a continuation indexed only by the six
summary statistics. No labeled regime assignments are enumerated. -/
def layerNumericPacketTransition (plain single late : Nat) (returnPresent : Bool)
    (fresh : LayerFreshPacketCounts) (continuation : LayerPlainRegimeSummary → Int) : Int :=
  weightedTableObservation (layerConePickerGroups plain single late) (fun cone =>
    weightedTableObservation (layerReturnPickerTable returnPresent) (fun ret =>
      AlternatingSign (layerFreshPacketPinned fresh) *
        continuation (layerPlainPacketSummary cone fresh
          (layerReturnPacketPrevious ret) (layerReturnPacketOlder ret) ret.snd.snd)))

noncomputable def layerSelectedConeProfileKinds (cones : FiniteListing C)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) : List LayerConePickerKind :=
  (layerSelectedConePickerListing cones plan selected).elements.map
    (fun c => layerConePickerKind (layerSelectedConePickerProfiles plan selected c))

/-- The numerical technology compiler is the exact full fixed-regime
sum for every continuation key, not only a selected scalar coefficient. -/
theorem layer_plain_fixed_numeric_packet_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (later : plan.depth ≠ 0)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) (counts : LayerFreshPacketCounts) :
    ((layerNonFreshEnabledAssignmentListing cones frees plan selected).elements.map (fun fixed =>
      layerPlainFreshPacketBranch cones frees layers plan selected (layerNonFreshBase plan selected fixed)
        old key counts)).sum =
      layerNumericPacketTransition
        (layerConePickerKindCount .plain (layerSelectedConeProfileKinds cones plan selected))
        (layerConePickerKindCount .single (layerSelectedConeProfileKinds cones plan selected))
        (layerConePickerKindCount .late (layerSelectedConeProfileKinds cones plan selected))
        (decide (0 < (layerSelectedReturnListing frees plan selected).elements.length)) counts
        (fun summary => layerPlainSummaryCellFutureSum cones frees layers plan selected summary old key) := by
  have first := layer_plain_fixed_two_packet_sum cones frees layers plan selected later old key counts
  refine first.trans ?_
  exact layer_cone_picker_group_counts_exact (layerSelectedConeProfileKinds cones plan selected)
    (fun cone => weightedTableObservation
      (layerReturnPickerTable (decide (0 < (layerSelectedReturnListing frees plan selected).elements.length)))
      (fun ret => layerPlainTwoPacketValue cones frees layers plan selected old key counts cone ret))

/-- The literal full signed plain step equals fresh multinomial
aggregation of the numerical incoming-regime compiler. Source-cell
choices remain in the displayed continuation, not in a hidden
representative or an assumed invariant. -/
theorem layer_plain_signed_step_numeric_packets (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (later : plan.depth ≠ 0)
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
            (fun summary => layerPlainSummaryCellFutureSum cones frees layers plan selected summary old key))).sum := by
  rw [layer_plain_signed_step_two_packets cones frees layers plan selected later old key]
  apply congrArg List.sum
  apply List.map_congr_left
  intro counts _
  apply congrArg (fun value => (colorPopulationVectorCoefficient
    (layerRegimeFreshListing frees plan selected) (productListing boolListing boolListing) counts : Int) * value)
  exact layer_cone_picker_group_counts_exact (layerSelectedConeProfileKinds cones plan selected)
    (fun cone => weightedTableObservation
      (layerReturnPickerTable (decide (0 < (layerSelectedReturnListing frees plan selected).elements.length)))
      (fun ret => layerPlainTwoPacketValue cones frees layers plan selected old key
        (fun code => (counts code).val) cone ret))

theorem layer_numeric_packet_empty (continuation : LayerPlainRegimeSummary → Int) :
    layerNumericPacketTransition 0 0 0 false (fun _ => 0) continuation =
      continuation ⟨0, 0, false, false, 0, 0⟩ := by
  simp [layerNumericPacketTransition, layerConePickerGroups, layerConePickerFold, layerReturnPickerTable,
    weightedTableObservation, layerFreshPacketPinned, AlternatingSign, layerPlainPacketSummary,
    layerFreshPacketPrevious, layerFreshPacketOlder, layerFreshPacketDirect,
    layerReturnPacketPrevious, layerReturnPacketOlder]

end ReducibleFlow.Formal

