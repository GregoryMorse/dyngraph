module
public import LayerTargetPackets
public import FiberPopulationPushforward

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {C : Type u} {F : Type w} {V : Type q}

open Classical

/-- Four independent color populations: U0, U1, P0, P1. -/
abbrev LayerFreshPacketCounts := Bool × Bool → Nat

noncomputable def layerFreshPacketCounts (vertices : FiniteListing V) (codes : V → Bool × Bool) :
    LayerFreshPacketCounts :=
  fun code => (colorPopulationVector vertices codes code).val

def layerFreshPacketPrevious (counts : LayerFreshPacketCounts) : Nat :=
  counts (false, false) + counts (false, true)

def layerFreshPacketOlder (counts : LayerFreshPacketCounts) : Nat :=
  counts (false, false) + counts (false, true) + counts (true, false) + counts (true, true)

def layerFreshPacketDirect (counts : LayerFreshPacketCounts) : Nat :=
  counts (false, true) + counts (true, true)

theorem layer_fresh_packet_previous (vertices : FiniteListing V) (codes : V → Bool × Bool) :
    (vertices.elements.map (fun v => bitValue (decide (layerRegimePreviousOpen (layerFreeRegime (codes v)))))).sum =
      layerFreshPacketPrevious (layerFreshPacketCounts vertices codes) := by
  calc
    _ = (vertices.elements.map (fun v => if (codes v).fst then 0 else 1)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro v _
      rw [bit_value_decide]
      cases shape : (codes v).fst <;> simp [layerFreeRegime, shape, layerRegimePreviousOpen]
    _ = ((productListing boolListing boolListing).elements.map (fun code =>
        (colorPopulationVector vertices codes code).val * (if code.fst then 0 else 1))).sum :=
      color_population_weighted_sum vertices (productListing boolListing boolListing) codes
        (fun code => if code.fst then 0 else 1)
    _ = _ := by
      simp [productListing, boolListing, listProduct, layerFreshPacketPrevious, layerFreshPacketCounts]

theorem layer_fresh_packet_older (vertices : FiniteListing V) (codes : V → Bool × Bool) :
    (vertices.elements.map (fun v => bitValue (decide (layerRegimeOlderOpen (layerFreeRegime (codes v)))))).sum =
      layerFreshPacketOlder (layerFreshPacketCounts vertices codes) := by
  calc
    _ = (vertices.elements.map (fun _ => 1)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro v _
      rw [bit_value_decide]
      cases shape : (codes v).fst <;> simp [layerFreeRegime, shape, layerRegimeOlderOpen]
    _ = ((productListing boolListing boolListing).elements.map (fun code =>
        (colorPopulationVector vertices codes code).val * 1)).sum :=
      color_population_weighted_sum vertices (productListing boolListing boolListing) codes (fun _ => 1)
    _ = _ := by
      simp [productListing, boolListing, listProduct, layerFreshPacketOlder, layerFreshPacketCounts,
        Nat.add_assoc]

theorem layer_fresh_packet_direct (vertices : FiniteListing V) (codes : V → Bool × Bool) :
    (vertices.elements.map (fun v => bitValue (layerRegimeDirectBit (layerFreeRegime (codes v))))).sum =
      layerFreshPacketDirect (layerFreshPacketCounts vertices codes) := by
  calc
    _ = (vertices.elements.map (fun v => bitValue (codes v).snd)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro v _
      cases shape : (codes v).fst <;> simp [layerFreeRegime, shape, layerRegimeDirectBit]
    _ = ((productListing boolListing boolListing).elements.map (fun code =>
        (colorPopulationVector vertices codes code).val * bitValue code.snd)).sum :=
      color_population_weighted_sum vertices (productListing boolListing boolListing) codes (fun code => bitValue code.snd)
    _ = _ := by
      simp [productListing, boolListing, listProduct, layerFreshPacketDirect, layerFreshPacketCounts, bitValue]

/-- The selected virtual return has at most one representative. -/
theorem layer_selected_return_unique (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (first second : LayerSelectedReturnVertex plan selected) : first = second := by
  apply Subtype.ext
  exact Option.some.inj (first.property.2.symm.trans second.property.2)

/-- The Boolean return picker is exactly the return-packet indicator sum. -/
theorem layer_return_packet_indicator (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (openRegime : LayerIncomingRegime → Prop) :
    ((layerSelectedReturnListing frees plan selected).elements.map
      (fun r => bitValue (decide (openRegime (regimes ⟨.inr r.val, r.property.1⟩))))).sum =
      bitValue (layerPlainReturnPicker plan selected.val regimes openRegime) := by
  let chosen : LayerSelectedReturnVertex plan selected → Prop :=
    fun r => openRegime (regimes ⟨.inr r.val, r.property.1⟩)
  have pickers : decide (∃ r : LayerSelectedReturnVertex plan selected, chosen r) =
      layerPlainReturnPicker plan selected.val regimes openRegime := by
    apply Bool.eq_iff_iff.mpr
    simp only [layerPlainReturnPicker, decide_eq_true_eq]
    constructor
    · rintro ⟨r, hit⟩
      exact ⟨r.val, r.property.2, r.property.1, hit⟩
    · rintro ⟨r, named, selectedR, hit⟩
      exact ⟨⟨r, selectedR, named⟩, hit⟩
  calc
    _ = selectionSize (layerSelectedReturnListing frees plan selected).elements chosen :=
      (selection_size_bit_sum _ chosen).symm
    _ = bitValue (decide (∃ r : LayerSelectedReturnVertex plan selected, chosen r)) :=
      selection_size_unique_bit_indicator (layerSelectedReturnListing frees plan selected) chosen
        (fun a b _ _ => layer_selected_return_unique plan selected a b)
    _ = _ := congrArg bitValue pickers

end ReducibleFlow.Formal

