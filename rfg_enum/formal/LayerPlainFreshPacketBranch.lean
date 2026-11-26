module
public import LayerPacketSigns

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- An explicit fresh-population value: no fresh-code representative is
chosen. The remaining source-cell sum is still labeled, and is not yet
an executable merged population-state recurrence. -/
noncomputable def layerPlainFreshPacketBranch (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) (counts : LayerFreshPacketCounts) : Int :=
  (((layerSelectedConePickerListing cones plan selected).elements.map
      (fun c => layerIncomingRegimeSign (base ⟨.inl c.val, c.property⟩))).prod *
    (AlternatingSign (layerFreshPacketPinned counts) *
      ((layerSelectedReturnListing frees plan selected).elements.map
        (fun r => layerIncomingRegimeSign (base ⟨.inr r.val, r.property.1⟩))).prod)) *
  layerPlainSummaryCellFutureSum cones frees layers plan selected
    (layerPlainPacketSummary (layerFreshConePacketKey cones plan selected base) counts
      (layerPlainReturnPicker plan selected.val base layerRegimePreviousOpen)
      (layerPlainReturnPicker plan selected.val base layerRegimeOlderOpen)
      (layerSelectedReturnDirectPacket frees plan selected base)) old key

theorem layer_plain_fresh_packet_branch_realization (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) base)
    (later : plan.depth ≠ 0) (old : LayerTrackedValues F) (key : Nat × Nat × Bool)
    (codes : LayerRegimeFreshVertex plan selected → Bool × Bool) :
    layerPlainRegimeBranch cones frees layers plan selected (layerFreshRegimes plan selected base codes) old key =
      layerPlainFreshPacketBranch cones frees layers plan selected base old key
        (layerFreshPacketCounts (layerRegimeFreshListing frees plan selected) codes) := by
  rw [layer_fresh_plain_packet_signed_branch cones frees layers plan selected base enabled later codes old key,
    layer_fresh_regime_packet_sign]
  rfl

/-- The complete four-color sum uses an explicit numeric branch at every
bounded population vector, with exact multinomial weights. Impossible
vectors are harmless because their already-proved coefficient is zero.
This step removes choice-based fresh representatives altogether. -/
theorem layer_plain_fresh_packet_population_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) base)
    (later : plan.depth ≠ 0) (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    ((generalPiListing (layerRegimeFreshListing frees plan selected)
      (fun _ => productListing boolListing boolListing)).elements.map (fun codes =>
        layerPlainRegimeBranch cones frees layers plan selected (layerFreshRegimes plan selected base codes) old key)).sum =
      ((colorPopulationVectorListing (layerRegimeFreshListing frees plan selected)
        (productListing boolListing boolListing)).elements.map (fun counts =>
          (colorPopulationVectorCoefficient (layerRegimeFreshListing frees plan selected)
            (productListing boolListing boolListing) counts : Int) *
          layerPlainFreshPacketBranch cones frees layers plan selected base old key (fun code => (counts code).val))).sum := by
  have replaced := congrArg List.sum (List.map_congr_left
    (l := (generalPiListing (layerRegimeFreshListing frees plan selected)
      (fun _ => productListing boolListing boolListing)).elements)
    (fun codes _ => layer_plain_fresh_packet_branch_realization cones frees layers plan selected base
      enabled later old key codes))
  exact replaced.trans (color_population_vector_weighted_grouping (layerRegimeFreshListing frees plan selected)
    (productListing boolListing boolListing)
    (fun counts => layerPlainFreshPacketBranch cones frees layers plan selected base old key
      (fun code => (counts code).val)))

end ReducibleFlow.Formal


