module
public import LayerPlainPacketSummary
public import BinomialKernel

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {C : Type u} {F : Type w} {V : Type q}

open Classical

theorem layer_free_regime_packet_sign (code : Bool × Bool) :
    layerIncomingRegimeSign (layerFreeRegime code) = AlternatingSign (bitValue code.fst) := by
  cases shape : code.fst <;> simp [layerFreeRegime, shape, layerIncomingRegimeSign, bitValue, AlternatingSign]

theorem layer_free_regime_sign_product (labels : List V) (codes : V → Bool × Bool) :
    (labels.map (fun v => layerIncomingRegimeSign (layerFreeRegime (codes v)))).prod =
      AlternatingSign ((labels.map (fun v => bitValue (codes v).fst)).sum) := by
  induction labels with
  | nil => simp [alternating_sign_zero]
  | cons v labels ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, ih,
      layer_free_regime_packet_sign, alternating_sign_add]

def layerFreshPacketPinned (counts : LayerFreshPacketCounts) : Nat :=
  counts (true, false) + counts (true, true)

theorem layer_fresh_packet_pinned (vertices : FiniteListing V) (codes : V → Bool × Bool) :
    (vertices.elements.map (fun v => bitValue (codes v).fst)).sum =
      layerFreshPacketPinned (layerFreshPacketCounts vertices codes) := by
  have counts := color_population_weighted_sum vertices (productListing boolListing boolListing)
    codes (fun code => bitValue code.fst)
  refine counts.trans ?_
  simp [productListing, boolListing, listProduct, layerFreshPacketPinned, layerFreshPacketCounts, bitValue]

theorem layer_fresh_packet_sign_product (vertices : FiniteListing V) (codes : V → Bool × Bool) :
    (vertices.elements.map (fun v => layerIncomingRegimeSign (layerFreeRegime (codes v)))).prod =
      AlternatingSign (layerFreshPacketPinned (layerFreshPacketCounts vertices codes)) := by
  rw [layer_free_regime_sign_product, layer_fresh_packet_pinned]

/-- The actual signed regime weight factors into cone, fresh-histogram,
and virtual-return packets; no return placeholder is absorbed into the
fresh parity. -/
theorem layer_fresh_regime_packet_sign (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (codes : LayerRegimeFreshVertex plan selected → Bool × Bool) :
    layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val)
      (layerFreshRegimes plan selected base codes) =
      ((layerSelectedConePickerListing cones plan selected).elements.map
        (fun c => layerIncomingRegimeSign (base ⟨.inl c.val, c.property⟩))).prod *
      (AlternatingSign (layerFreshPacketPinned
        (layerFreshPacketCounts (layerRegimeFreshListing frees plan selected) codes)) *
       ((layerSelectedReturnListing frees plan selected).elements.map
        (fun r => layerIncomingRegimeSign (base ⟨.inr r.val, r.property.1⟩))).prod) := by
  unfold layerRegimeAssignmentSign
  rw [layer_target_packet_product_integer]
  congr 1
  congr 1
  · calc
      _ = ((layerRegimeFreshListing frees plan selected).elements.map
          (fun f => layerIncomingRegimeSign (layerFreeRegime (codes f)))).prod := by
        apply congrArg List.prod
        apply List.map_congr_left
        intro f _
        rw [layer_fresh_regimes_fresh]
      _ = _ := layer_fresh_packet_sign_product (layerRegimeFreshListing frees plan selected) codes
  · apply congrArg List.prod
    apply List.map_congr_left
    intro r _
    have notOrdinary : ¬ plan.ret ≠ some r.val := fun ordinary => ordinary r.property.2
    simp only [layerFreshRegimes, dif_neg notOrdinary]

end ReducibleFlow.Formal


