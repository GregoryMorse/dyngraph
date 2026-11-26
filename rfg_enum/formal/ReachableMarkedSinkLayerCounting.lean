module
public import MarkedSinkPoolGraphs
public import ReachableHeaderLayerCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z p
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z} {P : Type p}

abbrev ReachableMarkedSinkLayerData (P : Type p) (leftOwner : A → I) (rightOwner : B → J)
    (leftMarks : I → Prop) (rightMarks : J → Prop) :=
  ReachableMarkedSinkPoolHeaderGraph P leftOwner leftMarks ×
    MarkedSinkHeaderGraph rightOwner rightMarks × RestrictedSinkCross rightOwner rightMarks I

def reachableMarkedSinkLayerDecode (leftOwner : A → I) (rightOwner : B → J)
    (leftMarks : I → Prop) (rightMarks : J → Prop)
    (data : ReachableMarkedSinkLayerData P leftOwner rightOwner leftMarks rightMarks) :
    ExactMarkedSinkPoolHeaderGraph P (Sum.map leftOwner rightOwner) (Sum.elim leftMarks rightMarks) leftSourceRequired := by
  let plainData : ReachableHeaderLayerData P leftOwner rightOwner :=
    (⟨forgetMarkedSinkPoolGraph data.fst.val, data.fst.property⟩, data.snd.fst.val, data.snd.snd.val)
  let decoded := reachableHeaderLayerDecode leftOwner rightOwner plainData
  have sinks : MarkedHeaderSinks (Sum.map leftOwner rightOwner) decoded.val.fst.val (Sum.elim leftMarks rightMarks) :=
    (reachable_layer_marked_sinks_iff leftOwner rightOwner _ _ _ leftMarks rightMarks).mpr
      ⟨data.fst.val.fst.property, data.snd.fst.property, data.snd.snd.property⟩
  exact ⟨(⟨decoded.val.fst, sinks⟩, decoded.val.snd), decoded.property⟩

noncomputable def reachableMarkedSinkLayerEncode (leftOwner : A → I) (rightOwner : B → J)
    (leftMarks : I → Prop) (rightMarks : J → Prop)
    (graph : ExactMarkedSinkPoolHeaderGraph P (Sum.map leftOwner rightOwner)
      (Sum.elim leftMarks rightMarks) leftSourceRequired) :
    ReachableMarkedSinkLayerData P leftOwner rightOwner leftMarks rightMarks := by
  let plainGraph : ExactPoolHeaderGraph P (Sum.map leftOwner rightOwner) leftSourceRequired :=
    ⟨forgetMarkedSinkPoolGraph graph.val, graph.property⟩
  let plain := reachableHeaderLayerEncode leftOwner rightOwner plainGraph
  have same := reachable_layer_header_roundtrip leftOwner rightOwner graph.val.fst.val.val graph.val.snd graph.property
  have sinks : MarkedHeaderSinks (Sum.map leftOwner rightOwner)
      (reachableLayerHeaderEdges plain.fst.val.fst.val plain.snd.fst.val (fun tail head => plain.snd.snd (tail, head)))
      (Sum.elim leftMarks rightMarks) := same.symm ▸ graph.val.fst.property
  have restrictions := (reachable_layer_marked_sinks_iff leftOwner rightOwner _ _ _ leftMarks rightMarks).mp sinks
  exact (⟨(⟨plain.fst.val.fst, restrictions.1⟩, plain.fst.val.snd), plain.fst.property⟩,
    ⟨plain.snd.fst, restrictions.2.1⟩, ⟨plain.snd.snd, restrictions.2.2⟩)

theorem reachable_marked_sink_layer_decode_encode (leftOwner : A → I) (rightOwner : B → J)
    (leftMarks : I → Prop) (rightMarks : J → Prop)
    (graph : ExactMarkedSinkPoolHeaderGraph P (Sum.map leftOwner rightOwner)
      (Sum.elim leftMarks rightMarks) leftSourceRequired) :
    reachableMarkedSinkLayerDecode leftOwner rightOwner leftMarks rightMarks
      (reachableMarkedSinkLayerEncode leftOwner rightOwner leftMarks rightMarks graph) = graph := by
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext (Subtype.ext
      (reachable_layer_header_roundtrip leftOwner rightOwner graph.val.fst.val.val graph.val.snd graph.property))
  · exact reachable_layer_pool_feeds_roundtrip leftOwner rightOwner graph.val.fst.val.val graph.val.snd graph.property

theorem reachable_marked_sink_layer_encode_decode (leftOwner : A → I) (rightOwner : B → J)
    (leftMarks : I → Prop) (rightMarks : J → Prop)
    (data : ReachableMarkedSinkLayerData P leftOwner rightOwner leftMarks rightMarks) :
    reachableMarkedSinkLayerEncode leftOwner rightOwner leftMarks rightMarks
      (reachableMarkedSinkLayerDecode leftOwner rightOwner leftMarks rightMarks data) = data := by
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (Subtype.ext rfl)
    · rfl
  · apply Prod.ext
    · exact Subtype.ext (Subtype.ext rfl)
    · apply Subtype.ext
      funext pair
      rfl

theorem reachable_marked_sink_layer_graph_count (pools : FiniteListing P)
    (leftTails : FiniteListing A) (rightTails : FiniteListing B)
    (leftHeads : FiniteListing I) (rightHeads : FiniteListing J)
    (leftOwner : A → I) (rightOwner : B → J) (leftMarks : I → Prop) (rightMarks : J → Prop) :
    finiteCardinality ⟨exactMarkedSinkPoolHeaderGraphListing pools (sumListing leftTails rightTails)
      (sumListing leftHeads rightHeads) (Sum.map leftOwner rightOwner) (Sum.elim leftMarks rightMarks) leftSourceRequired⟩ =
      finiteCardinality ⟨reachableMarkedSinkPoolHeaderGraphListing pools leftTails leftHeads leftOwner leftMarks⟩ *
        finiteCardinality ⟨markedSinkHeaderGraphListing rightTails rightHeads rightOwner rightMarks⟩ *
        2 ^ ((subtypeListing rightTails (fun tail => ¬ rightMarks (rightOwner tail))).elements.length * leftHeads.elements.length) := by
  let left := reachableMarkedSinkPoolHeaderGraphListing pools leftTails leftHeads leftOwner leftMarks
  let right := markedSinkHeaderGraphListing rightTails rightHeads rightOwner rightMarks
  let cross := restrictedSinkCrossListing rightTails leftHeads rightOwner rightMarks
  let data := productListing left (productListing right cross)
  have counted := cardinality_bijection
    ⟨exactMarkedSinkPoolHeaderGraphListing pools (sumListing leftTails rightTails)
      (sumListing leftHeads rightHeads) (Sum.map leftOwner rightOwner) (Sum.elim leftMarks rightMarks) leftSourceRequired⟩ ⟨data⟩
    (reachableMarkedSinkLayerEncode leftOwner rightOwner leftMarks rightMarks)
    (reachableMarkedSinkLayerDecode leftOwner rightOwner leftMarks rightMarks)
    (reachable_marked_sink_layer_decode_encode leftOwner rightOwner leftMarks rightMarks)
    (reachable_marked_sink_layer_encode_decode leftOwner rightOwner leftMarks rightMarks)
  rw [cardinality_product ⟨left⟩ ⟨productListing right cross⟩,
    cardinality_product ⟨right⟩ ⟨cross⟩, restricted_sink_cross_count rightTails leftHeads rightOwner rightMarks] at counted
  exact counted.trans (Nat.mul_assoc _ _ _).symm

end ReducibleFlow.Formal

