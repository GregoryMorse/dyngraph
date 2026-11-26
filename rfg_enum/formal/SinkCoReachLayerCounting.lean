module
public import SinkCoReachLayerSplitting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v w z p
variable {A : Type u} {B : Type v} {I : Type w} {J : Type z} {P : Type p}

theorem sink_co_reach_layer_decode_encode (leftOwner : A → I) (rightOwner : B → J)
    (graph : ExactCoReachSinkPoolHeaderGraph P (Sum.map leftOwner rightOwner) leftSourceRequired) :
    coReachSinkLayerDecode leftOwner rightOwner (coReachSinkLayerEncode leftOwner rightOwner graph) = graph := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (exact_sink_co_layer_edges_roundtrip leftOwner rightOwner graph)
    · exact co_reach_layer_pool_feeds_roundtrip _
  · exact exact_sink_co_layer_marks_roundtrip leftOwner rightOwner graph

theorem sink_co_reach_layer_encode_decode (leftOwner : A → I) (rightOwner : B → J)
    (pieces : CoReachSinkLayerPieces P leftOwner rightOwner) :
    coReachSinkLayerEncode leftOwner rightOwner (coReachSinkLayerDecode leftOwner rightOwner pieces) = pieces := by
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · exact Subtype.ext rfl
      · rfl
    · rfl
  · apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext rfl
    · exact co_reach_remaining_pool_feeds_roundtrip _

def sinkCoReachLayerLabels (leftOwner : A → I) (rightOwner : B → J) :
    LabelIso (ExactCoReachSinkPoolHeaderGraph P (Sum.map leftOwner rightOwner) leftSourceRequired)
      (CoReachSinkLayerPieces P leftOwner rightOwner) where
  forward := coReachSinkLayerEncode leftOwner rightOwner
  backward := coReachSinkLayerDecode leftOwner rightOwner
  left_inverse := sink_co_reach_layer_decode_encode leftOwner rightOwner
  right_inverse := sink_co_reach_layer_encode_decode leftOwner rightOwner

noncomputable def coReachSinkLayerPiecesListing (pools : FiniteListing P)
    (leftTails : FiniteListing A) (rightTails : FiniteListing B)
    (leftHeads : FiniteListing I) (rightHeads : FiniteListing J)
    (leftOwner : A → I) (rightOwner : B → J) : FiniteListing (CoReachSinkLayerPieces P leftOwner rightOwner) :=
  productListing (coReachSinkPoolHeaderGraphListing pools leftTails leftHeads leftOwner)
    (reachablePoolHeaderGraphListing (sumListing pools leftTails) rightTails rightHeads rightOwner)

theorem sink_co_reach_layer_graph_count (pools : FiniteListing P)
    (leftTails : FiniteListing A) (rightTails : FiniteListing B)
    (leftHeads : FiniteListing I) (rightHeads : FiniteListing J)
    (leftOwner : A → I) (rightOwner : B → J) :
    finiteCardinality ⟨exactCoReachSinkPoolHeaderGraphListing pools (sumListing leftTails rightTails)
      (sumListing leftHeads rightHeads) (Sum.map leftOwner rightOwner) leftSourceRequired⟩ =
      finiteCardinality ⟨coReachSinkPoolHeaderGraphListing pools leftTails leftHeads leftOwner⟩ *
        finiteCardinality ⟨reachablePoolHeaderGraphListing (sumListing pools leftTails) rightTails rightHeads rightOwner⟩ := by
  let pieces := coReachSinkLayerPiecesListing pools leftTails rightTails leftHeads rightHeads leftOwner rightOwner
  have counted := cardinality_bijection
    ⟨exactCoReachSinkPoolHeaderGraphListing pools (sumListing leftTails rightTails)
      (sumListing leftHeads rightHeads) (Sum.map leftOwner rightOwner) leftSourceRequired⟩ ⟨pieces⟩
    (coReachSinkLayerEncode leftOwner rightOwner) (coReachSinkLayerDecode leftOwner rightOwner)
    (sink_co_reach_layer_decode_encode leftOwner rightOwner) (sink_co_reach_layer_encode_decode leftOwner rightOwner)
  exact counted.trans (cardinality_product
    ⟨coReachSinkPoolHeaderGraphListing pools leftTails leftHeads leftOwner⟩
    ⟨reachablePoolHeaderGraphListing (sumListing pools leftTails) rightTails rightHeads rightOwner⟩ ⟨pieces⟩)

end ReducibleFlow.Formal

