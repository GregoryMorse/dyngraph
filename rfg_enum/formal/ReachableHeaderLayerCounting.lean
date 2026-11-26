module
public import PoolHeaderGraphs

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z p
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z} {P : Type p}

abbrev ReachableHeaderLayerData (P : Type p) (leftOwner : A → I) (rightOwner : B → J) :=
  ReachablePoolHeaderGraph P leftOwner × AcyclicHeaderGraph rightOwner × (B × I → Prop)

def reachableHeaderLayerDecode (leftOwner : A → I) (rightOwner : B → J)
    (data : ReachableHeaderLayerData P leftOwner rightOwner) :
    ExactPoolHeaderGraph P (Sum.map leftOwner rightOwner) leftSourceRequired :=
  ⟨(⟨reachableLayerHeaderEdges data.fst.val.fst.val data.snd.fst.val (fun tail head => data.snd.snd (tail, head)),
      (reachable_layer_header_proper_iff leftOwner rightOwner _ _ _).mpr
        ⟨data.fst.val.fst.property.1, data.snd.fst.property.1⟩,
      (reachable_layer_header_acyclic_iff leftOwner rightOwner _ _ _).mpr
        ⟨data.fst.val.fst.property.2, data.snd.fst.property.2⟩⟩,
    leftPoolFeeds data.fst.val.snd), by
    intro head
    cases head with
    | inl head =>
      have reached := (reachable_layer_header_pool_left_iff leftOwner rightOwner
        data.fst.val.fst.val data.snd.fst.val (fun tail head => data.snd.snd (tail, head)) data.fst.val.snd head).mpr
        (data.fst.property head)
      exact ⟨fun _ => True.intro, fun _ => reached⟩
    | inr head => exact ⟨reachable_layer_header_pool_right_false leftOwner rightOwner _ _ _ _ head, False.elim⟩⟩

noncomputable def reachableHeaderLayerEncode (leftOwner : A → I) (rightOwner : B → J)
    (graph : ExactPoolHeaderGraph P (Sum.map leftOwner rightOwner) leftSourceRequired) :
    ReachableHeaderLayerData P leftOwner rightOwner := by
  let left := fun tail head => graph.val.fst.val (.inl tail) (.inl head)
  let right := fun tail head => graph.val.fst.val (.inr tail) (.inr head)
  let cross := fun tail head => graph.val.fst.val (.inr tail) (.inl head)
  let feeds := fun pool head => graph.val.snd pool (.inl head)
  have edgeSame : reachableLayerHeaderEdges left right cross = graph.val.fst.val :=
    reachable_layer_header_roundtrip leftOwner rightOwner graph.val.fst.val graph.val.snd graph.property
  have feedSame : leftPoolFeeds feeds = graph.val.snd :=
    reachable_layer_pool_feeds_roundtrip leftOwner rightOwner graph.val.fst.val graph.val.snd graph.property
  have proper : ProperHeaderEdges leftOwner left ∧ ProperHeaderEdges rightOwner right :=
    (reachable_layer_header_proper_iff leftOwner rightOwner left right cross).mp (edgeSame.symm ▸ graph.val.fst.property.1)
  have acyclic : Acyclic (headerCondensation leftOwner left) ∧ Acyclic (headerCondensation rightOwner right) :=
    (reachable_layer_header_acyclic_iff leftOwner rightOwner left right cross).mp (edgeSame.symm ▸ graph.val.fst.property.2)
  refine (⟨(⟨left, proper.1, acyclic.1⟩, feeds), ?_⟩, ⟨right, proper.2, acyclic.2⟩, fun pair => cross pair.fst pair.snd)
  intro head
  apply (reachable_layer_header_pool_left_iff leftOwner rightOwner left right cross feeds head).mp
  rw [edgeSame, feedSame]
  exact (graph.property (.inl head)).mpr True.intro

theorem reachable_header_layer_decode_encode (leftOwner : A → I) (rightOwner : B → J)
    (graph : ExactPoolHeaderGraph P (Sum.map leftOwner rightOwner) leftSourceRequired) :
    reachableHeaderLayerDecode leftOwner rightOwner (reachableHeaderLayerEncode leftOwner rightOwner graph) = graph := by
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext (reachable_layer_header_roundtrip leftOwner rightOwner graph.val.fst.val graph.val.snd graph.property)
  · exact reachable_layer_pool_feeds_roundtrip leftOwner rightOwner graph.val.fst.val graph.val.snd graph.property

theorem reachable_header_layer_encode_decode (leftOwner : A → I) (rightOwner : B → J)
    (data : ReachableHeaderLayerData P leftOwner rightOwner) :
    reachableHeaderLayerEncode leftOwner rightOwner (reachableHeaderLayerDecode leftOwner rightOwner data) = data := by
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext rfl
    · rfl
  · apply Prod.ext
    · exact Subtype.ext rfl
    · funext pair
      rfl

theorem reachable_header_layer_graph_count (pools : FiniteListing P)
    (leftTails : FiniteListing A) (rightTails : FiniteListing B)
    (leftHeads : FiniteListing I) (rightHeads : FiniteListing J)
    (leftOwner : A → I) (rightOwner : B → J) :
    finiteCardinality ⟨exactPoolHeaderGraphListing pools (sumListing leftTails rightTails)
      (sumListing leftHeads rightHeads) (Sum.map leftOwner rightOwner) leftSourceRequired⟩ =
        finiteCardinality ⟨reachablePoolHeaderGraphListing pools leftTails leftHeads leftOwner⟩ *
          finiteCardinality ⟨acyclicHeaderGraphListing rightTails rightHeads rightOwner⟩ *
          2 ^ (rightTails.elements.length * leftHeads.elements.length) := by
  let left := reachablePoolHeaderGraphListing pools leftTails leftHeads leftOwner
  let right := acyclicHeaderGraphListing rightTails rightHeads rightOwner
  let cross := predicateListing (productListing rightTails leftHeads).elements (productListing rightTails leftHeads).complete
  let data := productListing left (productListing right cross)
  have counted := cardinality_bijection
    ⟨exactPoolHeaderGraphListing pools (sumListing leftTails rightTails)
      (sumListing leftHeads rightHeads) (Sum.map leftOwner rightOwner) leftSourceRequired⟩ ⟨data⟩
    (reachableHeaderLayerEncode leftOwner rightOwner) (reachableHeaderLayerDecode leftOwner rightOwner)
    (reachable_header_layer_decode_encode leftOwner rightOwner) (reachable_header_layer_encode_decode leftOwner rightOwner)
  rw [cardinality_product ⟨left⟩ ⟨productListing right cross⟩,
    cardinality_product ⟨right⟩ ⟨cross⟩, cardinality_predicates (productListing rightTails leftHeads),
    show (productListing rightTails leftHeads).elements.length = rightTails.elements.length * leftHeads.elements.length
      from listProduct_length _ _] at counted
  exact counted.trans (Nat.mul_assoc _ _ _).symm

end ReducibleFlow.Formal

