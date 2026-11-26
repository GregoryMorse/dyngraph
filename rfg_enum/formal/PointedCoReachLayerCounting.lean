module
public import PointedCoReachLayerSplitting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v w z p
variable {A : Type u} {B : Type v} {I : Type w} {J : Type z} {P : Type p}

theorem pointed_co_reach_layer_decode_encode (leftOwner : A → I) (rightOwner : B → J) (exit : I)
    (graph : ExactCoReachPointedPoolHeaderGraph P (Sum.map leftOwner rightOwner) (.inl exit) leftSourceRequired) :
    coReachPointedLayerDecode leftOwner rightOwner exit (coReachPointedLayerEncode leftOwner rightOwner exit graph) = graph := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext (exact_pointed_co_layer_edges_roundtrip leftOwner rightOwner exit graph)
  · exact co_reach_layer_pool_feeds_roundtrip _

theorem pointed_co_reach_layer_encode_decode (leftOwner : A → I) (rightOwner : B → J) (exit : I)
    (pieces : CoReachPointedLayerPieces P leftOwner rightOwner exit) :
    coReachPointedLayerEncode leftOwner rightOwner exit (coReachPointedLayerDecode leftOwner rightOwner exit pieces) = pieces := by
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext rfl
    · rfl
  · apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext rfl
    · exact co_reach_remaining_pool_feeds_roundtrip _

def pointedCoReachLayerLabels (leftOwner : A → I) (rightOwner : B → J) (exit : I) :
    LabelIso (ExactCoReachPointedPoolHeaderGraph P (Sum.map leftOwner rightOwner) (.inl exit) leftSourceRequired)
      (CoReachPointedLayerPieces P leftOwner rightOwner exit) where
  forward := coReachPointedLayerEncode leftOwner rightOwner exit
  backward := coReachPointedLayerDecode leftOwner rightOwner exit
  left_inverse := pointed_co_reach_layer_decode_encode leftOwner rightOwner exit
  right_inverse := pointed_co_reach_layer_encode_decode leftOwner rightOwner exit

noncomputable def coReachPointedLayerPiecesListing (pools : FiniteListing P)
    (leftTails : FiniteListing A) (rightTails : FiniteListing B)
    (leftHeads : FiniteListing I) (rightHeads : FiniteListing J)
    (leftOwner : A → I) (rightOwner : B → J) (exit : I) :
    FiniteListing (CoReachPointedLayerPieces P leftOwner rightOwner exit) :=
  productListing (coReachPointedPoolHeaderGraphListing pools leftTails leftHeads leftOwner exit)
    (reachablePoolHeaderGraphListing (sumListing pools leftTails) rightTails rightHeads rightOwner)

theorem pointed_co_reach_layer_graph_count (pools : FiniteListing P)
    (leftTails : FiniteListing A) (rightTails : FiniteListing B)
    (leftHeads : FiniteListing I) (rightHeads : FiniteListing J)
    (leftOwner : A → I) (rightOwner : B → J) (exit : I) :
    finiteCardinality ⟨exactCoReachPointedPoolHeaderGraphListing pools (sumListing leftTails rightTails)
      (sumListing leftHeads rightHeads) (Sum.map leftOwner rightOwner) (.inl exit) leftSourceRequired⟩ =
      finiteCardinality ⟨coReachPointedPoolHeaderGraphListing pools leftTails leftHeads leftOwner exit⟩ *
        finiteCardinality ⟨reachablePoolHeaderGraphListing (sumListing pools leftTails) rightTails rightHeads rightOwner⟩ := by
  let pieces := coReachPointedLayerPiecesListing pools leftTails rightTails leftHeads rightHeads leftOwner rightOwner exit
  have counted := cardinality_bijection
    ⟨exactCoReachPointedPoolHeaderGraphListing pools (sumListing leftTails rightTails)
      (sumListing leftHeads rightHeads) (Sum.map leftOwner rightOwner) (.inl exit) leftSourceRequired⟩ ⟨pieces⟩
    (coReachPointedLayerEncode leftOwner rightOwner exit) (coReachPointedLayerDecode leftOwner rightOwner exit)
    (pointed_co_reach_layer_decode_encode leftOwner rightOwner exit) (pointed_co_reach_layer_encode_decode leftOwner rightOwner exit)
  exact counted.trans (cardinality_product
    ⟨coReachPointedPoolHeaderGraphListing pools leftTails leftHeads leftOwner exit⟩
    ⟨reachablePoolHeaderGraphListing (sumListing pools leftTails) rightTails rightHeads rightOwner⟩ ⟨pieces⟩)

theorem exact_pointed_co_reach_missing_exit_zero {V : Type u} {C : Type v}
    (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing C)
    (owner : V → C) (exit : C) (required : C → Prop) (missing : ¬ required exit) :
    finiteCardinality ⟨exactCoReachPointedPoolHeaderGraphListing pools tails heads owner exit required⟩ = 0 :=
  cardinality_empty _ (fun graph => missing (exact_pointed_pool_exit_inside graph))

end ReducibleFlow.Formal

