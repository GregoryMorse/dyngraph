module
public import HeaderSourceLayers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z}

noncomputable def headerCrossListing {V : Type u} {C : Type v}
    (tails : FiniteListing V) (heads : FiniteListing C) : FiniteListing (V → C → Prop) :=
  let pairs := productListing tails heads
  let predicates := predicateListing pairs.elements pairs.complete
  listingFromCover (predicates.elements.map (fun bits tail head => bits (tail, head))) (by
    intro edges
    exact List.mem_map.mpr ⟨fun pair => edges pair.fst pair.snd, predicates.complete _, rfl⟩)

theorem header_cross_predicate_count {V : Type u} {C : Type v}
    (tails : FiniteListing V) (heads : FiniteListing C) :
    finiteCardinality ⟨headerCrossListing tails heads⟩ =
      2 ^ (tails.elements.length * heads.elements.length) := by
  let pairs := productListing tails heads
  let predicates := predicateListing pairs.elements pairs.complete
  rw [cardinality_bijection _ ⟨predicates⟩
    (fun edges pair => edges pair.fst pair.snd)
    (fun bits tail head => bits (tail, head)) (fun _ => rfl) (fun _ => rfl),
    cardinality_predicates pairs]
  exact congrArg (fun n => 2 ^ n) (listProduct_length _ _)

abbrev AcyclicHeaderGraph {V : Type u} {C : Type v} (owner : V → C) :=
  {edges : V → C → Prop // ProperHeaderEdges owner edges ∧ Acyclic (headerCondensation owner edges)}

noncomputable def acyclicHeaderGraphListing {V : Type u} {C : Type v}
    (tails : FiniteListing V) (heads : FiniteListing C) (owner : V → C) :
    FiniteListing (AcyclicHeaderGraph owner) := subtypeListing (headerCrossListing tails heads) _

abbrev SourceHeaderLayerGraph (leftOwner : A → I) (rightOwner : B → J) :=
  {edges : Sum A B → Sum I J → Prop //
    ProperHeaderEdges (Sum.map leftOwner rightOwner) edges ∧
    Acyclic (headerCondensation (Sum.map leftOwner rightOwner) edges) ∧
    ∀ i : I, Source (headerCondensation (Sum.map leftOwner rightOwner) edges) (.inl i)}

noncomputable def sourceHeaderLayerListing (leftTails : FiniteListing A) (rightTails : FiniteListing B)
    (leftHeads : FiniteListing I) (rightHeads : FiniteListing J)
    (leftOwner : A → I) (rightOwner : B → J) :
    FiniteListing (SourceHeaderLayerGraph leftOwner rightOwner) :=
  subtypeListing (headerCrossListing (sumListing leftTails rightTails) (sumListing leftHeads rightHeads)) _

abbrev SourceHeaderLayerData (A : Type u) {B : Type w} {J : Type z} (rightOwner : B → J) :=
  AcyclicHeaderGraph rightOwner × (A × J → Prop)

noncomputable def sourceHeaderLayerEncode (leftOwner : A → I) (rightOwner : B → J)
    (graph : SourceHeaderLayerGraph leftOwner rightOwner) : SourceHeaderLayerData A rightOwner :=
  (⟨fun b j => graph.val (.inr b) (.inr j), by
    have same := header_source_layer_roundtrip leftOwner rightOwner graph.val graph.property.2.2
    have proper : ProperHeaderEdges (Sum.map leftOwner rightOwner)
        (sourceHeaderLayerEdges (fun b j => graph.val (.inr b) (.inr j))
          (fun a j => graph.val (.inl a) (.inr j))) := same.symm ▸ graph.property.1
    have acyclic : Acyclic (headerCondensation (Sum.map leftOwner rightOwner)
        (sourceHeaderLayerEdges (fun b j => graph.val (.inr b) (.inr j))
          (fun a j => graph.val (.inl a) (.inr j)))) := same.symm ▸ graph.property.2.1
    exact ⟨(header_source_layer_proper_iff leftOwner rightOwner _ _).mp proper,
      (header_source_layer_acyclic_iff leftOwner rightOwner _ _).mp acyclic⟩⟩,
    fun pair => graph.val (.inl pair.fst) (.inr pair.snd))

def sourceHeaderLayerDecode (leftOwner : A → I) (rightOwner : B → J)
    (data : SourceHeaderLayerData A rightOwner) : SourceHeaderLayerGraph leftOwner rightOwner :=
  ⟨sourceHeaderLayerEdges data.fst.val (fun a j => data.snd (a, j)),
    (header_source_layer_proper_iff leftOwner rightOwner _ _).mpr data.fst.property.1,
    (header_source_layer_acyclic_iff leftOwner rightOwner _ _).mpr data.fst.property.2,
    header_source_layer_left_source leftOwner rightOwner _ _⟩

theorem source_header_layer_decode_encode (leftOwner : A → I) (rightOwner : B → J)
    (graph : SourceHeaderLayerGraph leftOwner rightOwner) :
    sourceHeaderLayerDecode leftOwner rightOwner (sourceHeaderLayerEncode leftOwner rightOwner graph) = graph :=
  Subtype.ext (header_source_layer_roundtrip leftOwner rightOwner graph.val graph.property.2.2)

theorem source_header_layer_encode_decode (leftOwner : A → I) (rightOwner : B → J)
    (data : SourceHeaderLayerData A rightOwner) :
    sourceHeaderLayerEncode leftOwner rightOwner (sourceHeaderLayerDecode leftOwner rightOwner data) = data := by
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · funext pair
    rfl

theorem header_source_layer_graph_count (leftTails : FiniteListing A) (rightTails : FiniteListing B)
    (leftHeads : FiniteListing I) (rightHeads : FiniteListing J)
    (leftOwner : A → I) (rightOwner : B → J) :
    finiteCardinality ⟨sourceHeaderLayerListing leftTails rightTails leftHeads rightHeads leftOwner rightOwner⟩ =
      finiteCardinality ⟨acyclicHeaderGraphListing rightTails rightHeads rightOwner⟩ *
        2 ^ (leftTails.elements.length * rightHeads.elements.length) := by
  let pairs := productListing leftTails rightHeads
  let predicates := predicateListing pairs.elements pairs.complete
  let data := productListing (acyclicHeaderGraphListing rightTails rightHeads rightOwner) predicates
  rw [cardinality_bijection _ ⟨data⟩
    (sourceHeaderLayerEncode leftOwner rightOwner) (sourceHeaderLayerDecode leftOwner rightOwner)
    (source_header_layer_decode_encode leftOwner rightOwner) (source_header_layer_encode_decode leftOwner rightOwner),
    cardinality_product ⟨acyclicHeaderGraphListing rightTails rightHeads rightOwner⟩ ⟨predicates⟩,
    cardinality_predicates pairs]
  rw [show pairs.elements.length = leftTails.elements.length * rightHeads.elements.length
    from listProduct_length _ _]

end ReducibleFlow.Formal

