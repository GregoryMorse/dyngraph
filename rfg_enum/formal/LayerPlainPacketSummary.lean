module
public import LayerReturnPacketRows

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

noncomputable def layerFreshConePacketKey (cones : FiniteListing C)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime) : LayerConePickerKey :=
  layerConePickerAssignmentKey (layerSelectedConePickerListing cones plan selected).elements
    (fun c => base ⟨.inl c.val, c.property⟩)

noncomputable def layerSelectedReturnDirectPacket (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime) : Nat :=
  ((layerSelectedReturnListing frees plan selected).elements.map
    (fun r => bitValue (layerRegimeDirectBit (base ⟨.inr r.val, r.property.1⟩)))).sum

/-- Numerical reconstruction of the six global fields; the return
placeholder is a separate, guarded packet, not a physical target. -/
def layerPlainPacketSummary (cone : LayerConePickerKey) (fresh : LayerFreshPacketCounts)
    (previousReturn olderReturn : Bool) (returnDirect : Nat) : LayerPlainRegimeSummary where
  previousTargets := cone.fst + layerFreshPacketPrevious fresh
  olderTargets := cone.fst + cone.snd.fst + layerFreshPacketOlder fresh
  previousReturn := previousReturn
  olderReturn := olderReturn
  direct := cone.snd.snd + layerFreshPacketDirect fresh + returnDirect
  returnDirect := returnDirect

theorem layer_fresh_plain_previous_packet (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (codes : LayerRegimeFreshVertex plan selected → Bool × Bool) :
    (layerPlainRegimeSummary cones frees plan selected (layerFreshRegimes plan selected base codes)).previousTargets =
      (layerFreshConePacketKey cones plan selected base).fst +
        layerFreshPacketPrevious (layerFreshPacketCounts (layerRegimeFreshListing frees plan selected) codes) := by
  change layerPlainPhysicalPickers cones frees plan selected.val
    (layerFreshRegimes plan selected base codes) layerRegimePreviousOpen = _
  rw [layer_physical_packet_pickers]
  calc
    _ = ((layerSelectedConePickerListing cones plan selected).elements.map
        (fun c => bitValue (decide (layerRegimePreviousOpen (base ⟨.inl c.val, c.property⟩))))).sum +
      ((layerRegimeFreshListing frees plan selected).elements.map
        (fun f => bitValue (decide (layerRegimePreviousOpen (layerFreeRegime (codes f)))))).sum := by
      congr 1
      apply congrArg List.sum
      apply List.map_congr_left
      intro f _
      rw [layer_fresh_regimes_fresh]
    _ = _ := by
      congr 1
      · exact (layer_cone_picker_assignment_previous
          (layerSelectedConePickerListing cones plan selected).elements
          (fun c => base ⟨.inl c.val, c.property⟩)).symm
      · exact layer_fresh_packet_previous (layerRegimeFreshListing frees plan selected) codes

theorem layer_fresh_plain_older_packet (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (codes : LayerRegimeFreshVertex plan selected → Bool × Bool) :
    (layerPlainRegimeSummary cones frees plan selected (layerFreshRegimes plan selected base codes)).olderTargets =
      (layerFreshConePacketKey cones plan selected base).fst +
        (layerFreshConePacketKey cones plan selected base).snd.fst +
        layerFreshPacketOlder (layerFreshPacketCounts (layerRegimeFreshListing frees plan selected) codes) := by
  change layerPlainPhysicalPickers cones frees plan selected.val
    (layerFreshRegimes plan selected base codes) layerRegimeOlderOpen = _
  rw [layer_physical_packet_pickers]
  calc
    _ = ((layerSelectedConePickerListing cones plan selected).elements.map
        (fun c => bitValue (decide (layerRegimeOlderOpen (base ⟨.inl c.val, c.property⟩))))).sum +
      ((layerRegimeFreshListing frees plan selected).elements.map
        (fun f => bitValue (decide (layerRegimeOlderOpen (layerFreeRegime (codes f)))))).sum := by
      congr 1
      apply congrArg List.sum
      apply List.map_congr_left
      intro f _
      rw [layer_fresh_regimes_fresh]
    _ = _ := by
      congr 1
      · exact (layer_cone_picker_assignment_older
          (layerSelectedConePickerListing cones plan selected).elements
          (fun c => base ⟨.inl c.val, c.property⟩)).symm
      · exact layer_fresh_packet_older (layerRegimeFreshListing frees plan selected) codes

theorem layer_fresh_plain_direct_packet (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (codes : LayerRegimeFreshVertex plan selected → Bool × Bool) :
    (layerPlainRegimeSummary cones frees plan selected (layerFreshRegimes plan selected base codes)).direct =
      (layerFreshConePacketKey cones plan selected base).snd.snd +
        layerFreshPacketDirect (layerFreshPacketCounts (layerRegimeFreshListing frees plan selected) codes) +
        layerSelectedReturnDirectPacket frees plan selected base := by
  change selectionSize (layerNextTargetListing cones frees selected.val).elements
    (fun target => layerRegimeDirectBit (layerFreshRegimes plan selected base codes target) = true) = _
  rw [layer_target_packet_direct]
  calc
    _ = ((layerSelectedConePickerListing cones plan selected).elements.map
        (fun c => bitValue (layerRegimeDirectBit (base ⟨.inl c.val, c.property⟩)))).sum +
      (((layerRegimeFreshListing frees plan selected).elements.map
        (fun f => bitValue (layerRegimeDirectBit (layerFreeRegime (codes f))))).sum +
       layerSelectedReturnDirectPacket frees plan selected base) := by
      congr 1
      congr 1
      · apply congrArg List.sum
        apply List.map_congr_left
        intro f _
        rw [layer_fresh_regimes_fresh]
      · exact layer_fresh_return_direct_fixed frees plan selected base codes
    _ = (layerFreshConePacketKey cones plan selected base).snd.snd +
        (layerFreshPacketDirect (layerFreshPacketCounts (layerRegimeFreshListing frees plan selected) codes) +
          layerSelectedReturnDirectPacket frees plan selected base) := by
      congr 1
      · exact (layer_cone_picker_assignment_direct
          (layerSelectedConePickerListing cones plan selected).elements
          (fun c => base ⟨.inl c.val, c.property⟩)).symm
      · congr 1
        exact layer_fresh_packet_direct (layerRegimeFreshListing frees plan selected) codes
    _ = _ := by omega

theorem layer_fresh_plain_return_direct_packet (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (codes : LayerRegimeFreshVertex plan selected → Bool × Bool) :
    (layerPlainRegimeSummary cones frees plan selected (layerFreshRegimes plan selected base codes)).returnDirect =
      layerSelectedReturnDirectPacket frees plan selected base := by
  change layerNextReturnRowCount cones frees plan selected
    (fun target => layerRegimeDirectBit (layerFreshRegimes plan selected base codes target) = true) = _
  rw [layer_next_return_packet_direct]
  exact layer_fresh_return_direct_fixed frees plan selected base codes

theorem layer_plain_regime_summary_ext (first second : LayerPlainRegimeSummary)
    (previous : first.previousTargets = second.previousTargets)
    (older : first.olderTargets = second.olderTargets)
    (previousReturn : first.previousReturn = second.previousReturn)
    (olderReturn : first.olderReturn = second.olderReturn)
    (direct : first.direct = second.direct)
    (returnDirect : first.returnDirect = second.returnDirect) : first = second := by
  cases first
  cases second
  cases previous
  cases older
  cases previousReturn
  cases olderReturn
  cases direct
  cases returnDirect
  rfl

/-- All six statistics of the literal transition are computed by the
cone key, the four fresh populations, and the separate return packet.
No enabled-assignment or future-invariance assumption is required. -/
theorem layer_fresh_plain_packet_summary_exact (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (codes : LayerRegimeFreshVertex plan selected → Bool × Bool) :
    layerPlainRegimeSummary cones frees plan selected (layerFreshRegimes plan selected base codes) =
      layerPlainPacketSummary (layerFreshConePacketKey cones plan selected base)
        (layerFreshPacketCounts (layerRegimeFreshListing frees plan selected) codes)
        (layerPlainReturnPicker plan selected.val base layerRegimePreviousOpen)
        (layerPlainReturnPicker plan selected.val base layerRegimeOlderOpen)
        (layerSelectedReturnDirectPacket frees plan selected base) := by
  apply layer_plain_regime_summary_ext
  · exact layer_fresh_plain_previous_packet cones frees plan selected base codes
  · exact layer_fresh_plain_older_packet cones frees plan selected base codes
  · exact layer_fresh_return_picker_fixed plan selected base codes layerRegimePreviousOpen
  · exact layer_fresh_return_picker_fixed plan selected base codes layerRegimeOlderOpen
  · exact layer_fresh_plain_direct_packet cones frees plan selected base codes
  · exact layer_fresh_plain_return_direct_packet cones frees plan selected base codes

/-- Every actual compatible source configuration is retained when the
summary is replaced by its numerical cone/fresh/return reconstruction. -/
theorem layer_fresh_plain_packet_configuration_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) base)
    (later : plan.depth ≠ 0) (codes : LayerRegimeFreshVertex plan selected → Bool × Bool)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    ((layerRegimeConfigurationListing (layerNextTargetListing cones frees selected.val) frees
      (LayerNextProfiles plan selected.val) (layerFreshRegimes plan selected base codes)).elements.map (fun config =>
        layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
          (layerRawTrackedNext cones frees plan selected config.val old) key)).sum =
      layerPlainSummaryCellFutureSum cones frees layers plan selected
        (layerPlainPacketSummary (layerFreshConePacketKey cones plan selected base)
          (layerFreshPacketCounts (layerRegimeFreshListing frees plan selected) codes)
          (layerPlainReturnPicker plan selected.val base layerRegimePreviousOpen)
          (layerPlainReturnPicker plan selected.val base layerRegimeOlderOpen)
          (layerSelectedReturnDirectPacket frees plan selected base)) old key := by
  rw [layer_plain_enabled_configuration_summary cones frees layers plan selected
    (layerFreshRegimes plan selected base codes)
    (layer_fresh_regimes_enabled plan selected base enabled later codes) old key,
    layer_fresh_plain_packet_summary_exact]

theorem layer_fresh_plain_packet_signed_branch (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) base)
    (later : plan.depth ≠ 0) (codes : LayerRegimeFreshVertex plan selected → Bool × Bool)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerPlainRegimeBranch cones frees layers plan selected (layerFreshRegimes plan selected base codes) old key =
      layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val)
        (layerFreshRegimes plan selected base codes) *
      layerPlainSummaryCellFutureSum cones frees layers plan selected
        (layerPlainPacketSummary (layerFreshConePacketKey cones plan selected base)
          (layerFreshPacketCounts (layerRegimeFreshListing frees plan selected) codes)
          (layerPlainReturnPicker plan selected.val base layerRegimePreviousOpen)
          (layerPlainReturnPicker plan selected.val base layerRegimeOlderOpen)
          (layerSelectedReturnDirectPacket frees plan selected base)) old key := by
  rw [layer_plain_regime_branch_summary cones frees layers plan selected
    (layerFreshRegimes plan selected base codes)
    (layer_fresh_regimes_enabled plan selected base enabled later codes) old key,
    layer_fresh_plain_packet_summary_exact]

end ReducibleFlow.Formal

