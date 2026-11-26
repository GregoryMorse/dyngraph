module
public import LayerFreshPacketCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- Literal return-edge counts agree with the separately guarded return
picker, including absent and unselected return placeholders. -/
theorem layer_next_return_picker_count (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (openRegime : LayerIncomingRegime → Prop) :
    layerNextReturnRowCount cones frees plan selected (fun target => openRegime (regimes target)) =
      bitValue (layerPlainReturnPicker plan selected.val regimes openRegime) := by
  unfold layerNextReturnRowCount
  cases named : plan.ret with
  | none =>
    have absent : ¬ ∃ r, plan.ret = some r ∧
        ∃ chosen : selected.val (.inr r), openRegime (regimes ⟨.inr r, chosen⟩) := by
      rintro ⟨r, hit, _⟩
      rw [named] at hit
      cases hit
    change 0 = bitValue (decide (∃ r, plan.ret = some r ∧
      ∃ chosen : selected.val (.inr r), openRegime (regimes ⟨.inr r, chosen⟩)))
    rw [bit_value_decide, if_neg absent]
  | some r =>
    have pickers : decide (∃ target : {node : Sum C F // selected.val node},
        target.val = .inr r ∧ openRegime (regimes target)) =
        layerPlainReturnPicker plan selected.val regimes openRegime := by
      apply Bool.eq_iff_iff.mpr
      simp only [layerPlainReturnPicker, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨node, chosen⟩, hit, opened⟩
        cases hit
        exact ⟨r, named, chosen, opened⟩
      · rintro ⟨other, namedOther, chosen, opened⟩
        have same : other = r := Option.some.inj (namedOther.symm.trans named)
        subst other
        exact ⟨⟨.inr r, chosen⟩, rfl, opened⟩
    calc
      _ = bitValue (decide (∃ target : {node : Sum C F // selected.val node},
          target.val = .inr r ∧ openRegime (regimes target))) :=
        selection_size_unique_bit_indicator (layerNextTargetListing cones frees selected.val) _
          (fun a b first second => Subtype.ext (first.1.trans second.1.symm))
      _ = _ := congrArg bitValue pickers

theorem layer_next_return_packet_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (openRegime : LayerIncomingRegime → Prop) :
    layerNextReturnRowCount cones frees plan selected (fun target => openRegime (regimes target)) =
      ((layerSelectedReturnListing frees plan selected).elements.map
        (fun r => bitValue (decide (openRegime (regimes ⟨.inr r.val, r.property.1⟩))))).sum :=
  (layer_next_return_picker_count cones frees plan selected regimes openRegime).trans
    (layer_return_packet_indicator frees plan selected regimes openRegime).symm

theorem layer_next_return_packet_direct (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime) :
    layerNextReturnRowCount cones frees plan selected
      (fun target => layerRegimeDirectBit (regimes target) = true) =
      ((layerSelectedReturnListing frees plan selected).elements.map
        (fun r => bitValue (layerRegimeDirectBit (regimes ⟨.inr r.val, r.property.1⟩)))).sum := by
  rw [layer_next_return_packet_sum cones frees plan selected regimes
    (fun regime => layerRegimeDirectBit regime = true)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  rw [bit_value_decide]
  cases shape : layerRegimeDirectBit (regimes ⟨.inr r.val, r.property.1⟩) <;> simp [bitValue]

/-- Replacing ordinary fresh regimes leaves the virtual-return picker
unchanged; named return coordinates are never counted as fresh. -/
theorem layer_fresh_return_picker_fixed (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (codes : LayerRegimeFreshVertex plan selected → Bool × Bool)
    (openRegime : LayerIncomingRegime → Prop) :
    layerPlainReturnPicker plan selected.val (layerFreshRegimes plan selected base codes) openRegime =
      layerPlainReturnPicker plan selected.val base openRegime := by
  apply Bool.eq_iff_iff.mpr
  simp only [layerPlainReturnPicker, decide_eq_true_eq]
  constructor
  · rintro ⟨r, named, chosen, opened⟩
    have notOrdinary : ¬ plan.ret ≠ some r := fun ordinary => ordinary named
    refine ⟨r, named, chosen, ?_⟩
    simpa only [layerFreshRegimes, dif_neg notOrdinary] using opened
  · rintro ⟨r, named, chosen, opened⟩
    have notOrdinary : ¬ plan.ret ≠ some r := fun ordinary => ordinary named
    refine ⟨r, named, chosen, ?_⟩
    simpa only [layerFreshRegimes, dif_neg notOrdinary] using opened

theorem layer_fresh_return_direct_fixed (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (codes : LayerRegimeFreshVertex plan selected → Bool × Bool) :
    ((layerSelectedReturnListing frees plan selected).elements.map (fun r =>
      bitValue (layerRegimeDirectBit (layerFreshRegimes plan selected base codes
        ⟨.inr r.val, r.property.1⟩)))).sum =
      ((layerSelectedReturnListing frees plan selected).elements.map (fun r =>
        bitValue (layerRegimeDirectBit (base ⟨.inr r.val, r.property.1⟩)))).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  have notOrdinary : ¬ plan.ret ≠ some r.val := fun ordinary => ordinary r.property.2
  simp only [layerFreshRegimes, dif_neg notOrdinary]

end ReducibleFlow.Formal

