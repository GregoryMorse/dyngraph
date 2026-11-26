module
public import EquivariantRestrictedSinkCross
public import EquivariantReachableHeaderLayers
public import ReachableMarkedSinkLayerCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z p
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z} {P : Type p}

abbrev EquivariantReachableMarkedSinkLayerData (leftOwner : A → I) (rightOwner : B → J)
    (leftMarks : I → Prop) (rightMarks : J → Prop)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (poolPermutation : LabelIso P P) :=
  EquivariantReachableMarkedPoolHeaderGraph leftOwner leftMarks leftTail leftHead poolPermutation ×
    EquivariantMarkedSinkHeaderGraph rightOwner rightMarks rightTail rightHead ×
      EquivariantRestrictedSinkCross rightOwner rightMarks rightTail leftHead

def equivariantReachableMarkedSinkLayerDecode (leftOwner : A → I) (rightOwner : B → J)
    (leftMarks : I → Prop) (rightMarks : J → Prop)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (poolPermutation : LabelIso P P)
    (data : EquivariantReachableMarkedSinkLayerData leftOwner rightOwner leftMarks rightMarks
      leftTail rightTail leftHead rightHead poolPermutation) :
    EquivariantExactMarkedPoolHeaderGraph (Sum.map leftOwner rightOwner) (Sum.elim leftMarks rightMarks)
      (leftTail.sum rightTail) (leftHead.sum rightHead) poolPermutation leftSourceRequired := by
  let plainData : EquivariantReachableHeaderLayerData leftOwner rightOwner leftTail rightTail leftHead rightHead poolPermutation :=
    (⟨data.fst.val.val, data.fst.property⟩,
      ⟨data.snd.fst.val.val, data.snd.fst.property⟩, data.snd.snd.val)
  let decoded := equivariantReachableHeaderLayerDecode leftOwner rightOwner leftTail rightTail leftHead rightHead poolPermutation plainData
  have sinks : MarkedHeaderSinks (Sum.map leftOwner rightOwner) decoded.val.val.fst.val
      (Sum.elim leftMarks rightMarks) :=
    (reachable_layer_marked_sinks_iff leftOwner rightOwner _ _ _ leftMarks rightMarks).mpr
      ⟨data.fst.val.property, data.snd.fst.val.property, data.snd.snd.property⟩
  exact ⟨⟨decoded.val, sinks⟩, decoded.property⟩

noncomputable def equivariantReachableMarkedSinkLayerEncode (leftOwner : A → I) (rightOwner : B → J)
    (leftMarks : I → Prop) (rightMarks : J → Prop)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (poolPermutation : LabelIso P P)
    (graph : EquivariantExactMarkedPoolHeaderGraph (Sum.map leftOwner rightOwner) (Sum.elim leftMarks rightMarks)
      (leftTail.sum rightTail) (leftHead.sum rightHead) poolPermutation leftSourceRequired) :
    EquivariantReachableMarkedSinkLayerData leftOwner rightOwner leftMarks rightMarks
      leftTail rightTail leftHead rightHead poolPermutation := by
  let plainGraph : EquivariantExactPoolHeaderGraph (Sum.map leftOwner rightOwner)
      (leftTail.sum rightTail) (leftHead.sum rightHead) poolPermutation leftSourceRequired :=
    ⟨graph.val.val, graph.property⟩
  let plain := equivariantReachableHeaderLayerEncode leftOwner rightOwner leftTail rightTail leftHead rightHead poolPermutation plainGraph
  have same := reachable_layer_header_roundtrip leftOwner rightOwner
    graph.val.val.val.fst.val graph.val.val.val.snd graph.property
  have sinks : MarkedHeaderSinks (Sum.map leftOwner rightOwner)
      (reachableLayerHeaderEdges plain.fst.val.val.fst.val plain.snd.fst.val
        (fun tail head => plain.snd.snd.val (tail, head))) (Sum.elim leftMarks rightMarks) :=
    same.symm ▸ graph.val.property
  have restrictions := (reachable_layer_marked_sinks_iff leftOwner rightOwner _ _ _ leftMarks rightMarks).mp sinks
  exact (⟨⟨plain.fst.val, restrictions.1⟩, plain.fst.property⟩,
    ⟨⟨plain.snd.fst.val, restrictions.2.1⟩, plain.snd.fst.property⟩,
    ⟨plain.snd.snd, restrictions.2.2⟩)

theorem equivariant_reachable_marked_sink_layer_decode_encode (leftOwner : A → I) (rightOwner : B → J)
    (leftMarks : I → Prop) (rightMarks : J → Prop)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (poolPermutation : LabelIso P P)
    (graph : EquivariantExactMarkedPoolHeaderGraph (Sum.map leftOwner rightOwner) (Sum.elim leftMarks rightMarks)
      (leftTail.sum rightTail) (leftHead.sum rightHead) poolPermutation leftSourceRequired) :
    equivariantReachableMarkedSinkLayerDecode leftOwner rightOwner leftMarks rightMarks leftTail rightTail leftHead rightHead poolPermutation
      (equivariantReachableMarkedSinkLayerEncode leftOwner rightOwner leftMarks rightMarks leftTail rightTail leftHead rightHead poolPermutation graph) = graph := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun value => value.val.val)
    (equivariant_reachable_header_layer_decode_encode leftOwner rightOwner leftTail rightTail leftHead rightHead poolPermutation
      ⟨graph.val.val, graph.property⟩)

theorem equivariant_reachable_marked_sink_layer_encode_decode (leftOwner : A → I) (rightOwner : B → J)
    (leftMarks : I → Prop) (rightMarks : J → Prop)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (poolPermutation : LabelIso P P)
    (data : EquivariantReachableMarkedSinkLayerData leftOwner rightOwner leftMarks rightMarks
      leftTail rightTail leftHead rightHead poolPermutation) :
    equivariantReachableMarkedSinkLayerEncode leftOwner rightOwner leftMarks rightMarks leftTail rightTail leftHead rightHead poolPermutation
      (equivariantReachableMarkedSinkLayerDecode leftOwner rightOwner leftMarks rightMarks leftTail rightTail leftHead rightHead poolPermutation data) = data := by
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    rfl
  · apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      rfl
    · apply Subtype.ext
      apply Subtype.ext
      rfl

noncomputable def equivariantReachableMarkedSinkLayerLabels (leftOwner : A → I) (rightOwner : B → J)
    (leftMarks : I → Prop) (rightMarks : J → Prop)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (poolPermutation : LabelIso P P) :
    LabelIso
      (EquivariantExactMarkedPoolHeaderGraph (Sum.map leftOwner rightOwner) (Sum.elim leftMarks rightMarks)
        (leftTail.sum rightTail) (leftHead.sum rightHead) poolPermutation leftSourceRequired)
      (EquivariantReachableMarkedSinkLayerData leftOwner rightOwner leftMarks rightMarks leftTail rightTail leftHead rightHead poolPermutation) where
  forward := equivariantReachableMarkedSinkLayerEncode leftOwner rightOwner leftMarks rightMarks leftTail rightTail leftHead rightHead poolPermutation
  backward := equivariantReachableMarkedSinkLayerDecode leftOwner rightOwner leftMarks rightMarks leftTail rightTail leftHead rightHead poolPermutation
  left_inverse := equivariant_reachable_marked_sink_layer_decode_encode leftOwner rightOwner leftMarks rightMarks leftTail rightTail leftHead rightHead poolPermutation
  right_inverse := equivariant_reachable_marked_sink_layer_encode_decode leftOwner rightOwner leftMarks rightMarks leftTail rightTail leftHead rightHead poolPermutation

/-- An actual equivariant marked reached layer splits into its reached
and unreached marked graphs and only the admissible invariant cross edges. -/
theorem equivariant_reachable_marked_sink_layer_count (pools : FiniteListing P)
    (leftTails : FiniteListing A) (rightTails : FiniteListing B)
    (leftHeads : FiniteListing I) (rightHeads : FiniteListing J)
    (leftOwner : A → I) (rightOwner : B → J) (leftMarks : I → Prop) (rightMarks : J → Prop)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (poolPermutation : LabelIso P P) :
    finiteCardinality ⟨equivariantExactMarkedPoolHeaderGraphListing pools (sumListing leftTails rightTails) (sumListing leftHeads rightHeads)
      (Sum.map leftOwner rightOwner) (Sum.elim leftMarks rightMarks)
      (leftTail.sum rightTail) (leftHead.sum rightHead) poolPermutation leftSourceRequired⟩ =
      finiteCardinality ⟨equivariantReachableMarkedPoolHeaderGraphListing pools leftTails leftHeads leftOwner leftMarks leftTail leftHead poolPermutation⟩ *
      finiteCardinality ⟨equivariantMarkedSinkHeaderGraphListing rightTails rightHeads rightOwner rightMarks rightTail rightHead⟩ *
      finiteCardinality ⟨equivariantRestrictedSinkCrossListing rightTails leftHeads rightOwner rightMarks rightTail leftHead⟩ := by
  let left := equivariantReachableMarkedPoolHeaderGraphListing pools leftTails leftHeads leftOwner leftMarks leftTail leftHead poolPermutation
  let right := equivariantMarkedSinkHeaderGraphListing rightTails rightHeads rightOwner rightMarks rightTail rightHead
  let cross := equivariantRestrictedSinkCrossListing rightTails leftHeads rightOwner rightMarks rightTail leftHead
  let data := productListing left (productListing right cross)
  let labels := equivariantReachableMarkedSinkLayerLabels leftOwner rightOwner leftMarks rightMarks leftTail rightTail leftHead rightHead poolPermutation
  have counted := cardinality_bijection
    ⟨equivariantExactMarkedPoolHeaderGraphListing pools (sumListing leftTails rightTails) (sumListing leftHeads rightHeads)
      (Sum.map leftOwner rightOwner) (Sum.elim leftMarks rightMarks)
      (leftTail.sum rightTail) (leftHead.sum rightHead) poolPermutation leftSourceRequired⟩ ⟨data⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_product ⟨left⟩ ⟨productListing right cross⟩,
    cardinality_product ⟨right⟩ ⟨cross⟩] at counted
  exact counted.trans (Nat.mul_assoc _ _ _).symm

end ReducibleFlow.Formal


