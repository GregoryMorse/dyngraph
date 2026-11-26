module
public import HeaderSinkLayers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z}

abbrev MarkedSinkHeaderGraph {V : Type u} {C : Type v} (owner : V → C) (marked : C → Prop) :=
  {graph : AcyclicHeaderGraph owner // MarkedHeaderSinks owner graph.val marked}

noncomputable def markedSinkHeaderGraphListing {V : Type u} {C : Type v}
    (tails : FiniteListing V) (heads : FiniteListing C) (owner : V → C) (marked : C → Prop) :
    FiniteListing (MarkedSinkHeaderGraph owner marked) :=
  subtypeListing (acyclicHeaderGraphListing tails heads owner) _

abbrev SinkHeaderLayerData (leftOwner : A → I) (J : Type z) :=
  AcyclicHeaderGraph leftOwner × (A × J → Prop)

noncomputable def sinkHeaderLayerEncode (leftOwner : A → I) (rightOwner : B → J)
    (graph : MarkedSinkHeaderGraph (Sum.map leftOwner rightOwner) rightSinkRequired) :
    SinkHeaderLayerData leftOwner J :=
  (⟨fun tail head => graph.val.val (.inl tail) (.inl head), by
      have same := sink_header_layer_roundtrip leftOwner rightOwner graph.val.val graph.property
      exact ⟨(sink_header_layer_proper_iff leftOwner rightOwner _ _).mp (same.symm ▸ graph.val.property.1),
        (sink_header_layer_acyclic_iff leftOwner rightOwner _ _).mp (same.symm ▸ graph.val.property.2)⟩⟩,
    fun pair => graph.val.val (.inl pair.fst) (.inr pair.snd))

def sinkHeaderLayerDecode (leftOwner : A → I) (rightOwner : B → J)
    (data : SinkHeaderLayerData leftOwner J) :
    MarkedSinkHeaderGraph (Sum.map leftOwner rightOwner) rightSinkRequired :=
  ⟨⟨sinkHeaderLayerEdges data.fst.val (fun tail head => data.snd (tail, head)),
      (sink_header_layer_proper_iff leftOwner rightOwner _ _).mpr data.fst.property.1,
      (sink_header_layer_acyclic_iff leftOwner rightOwner _ _).mpr data.fst.property.2⟩,
    sink_header_layer_marked_sinks leftOwner rightOwner _ _⟩

theorem sink_header_layer_decode_encode (leftOwner : A → I) (rightOwner : B → J)
    (graph : MarkedSinkHeaderGraph (Sum.map leftOwner rightOwner) rightSinkRequired) :
    sinkHeaderLayerDecode leftOwner rightOwner (sinkHeaderLayerEncode leftOwner rightOwner graph) = graph :=
  Subtype.ext (Subtype.ext (sink_header_layer_roundtrip leftOwner rightOwner graph.val.val graph.property))

theorem sink_header_layer_encode_decode (leftOwner : A → I) (rightOwner : B → J)
    (data : SinkHeaderLayerData leftOwner J) :
    sinkHeaderLayerEncode leftOwner rightOwner (sinkHeaderLayerDecode leftOwner rightOwner data) = data := by
  apply Prod.ext
  · exact Subtype.ext rfl
  · funext pair
    rfl

theorem header_sink_layer_graph_count (leftTails : FiniteListing A) (rightTails : FiniteListing B)
    (leftHeads : FiniteListing I) (rightHeads : FiniteListing J)
    (leftOwner : A → I) (rightOwner : B → J) :
    finiteCardinality ⟨markedSinkHeaderGraphListing (sumListing leftTails rightTails)
      (sumListing leftHeads rightHeads) (Sum.map leftOwner rightOwner) rightSinkRequired⟩ =
      finiteCardinality ⟨acyclicHeaderGraphListing leftTails leftHeads leftOwner⟩ *
        2 ^ (leftTails.elements.length * rightHeads.elements.length) := by
  let pairs := productListing leftTails rightHeads
  let predicates := predicateListing pairs.elements pairs.complete
  let data := productListing (acyclicHeaderGraphListing leftTails leftHeads leftOwner) predicates
  rw [cardinality_bijection _ ⟨data⟩
    (sinkHeaderLayerEncode leftOwner rightOwner) (sinkHeaderLayerDecode leftOwner rightOwner)
    (sink_header_layer_decode_encode leftOwner rightOwner) (sink_header_layer_encode_decode leftOwner rightOwner),
    cardinality_product ⟨acyclicHeaderGraphListing leftTails leftHeads leftOwner⟩ ⟨predicates⟩,
    cardinality_predicates pairs]
  rw [show pairs.elements.length = leftTails.elements.length * rightHeads.elements.length
    from listProduct_length _ _]

end ReducibleFlow.Formal

