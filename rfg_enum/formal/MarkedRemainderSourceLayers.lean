module
public import MarkedHeaderGraphRelabeling
public import FiniteMarkedSelection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z}

open Classical

def markedRemainderLayerSources (marked : J → Prop) : Sum I J → Prop :=
  Sum.elim (fun _ => True) marked

def unmarkedLayerCross (marked : J → Prop)
    (cross : A × {j : J // ¬ marked j} → Prop) (a : A) (j : J) : Prop :=
  ∃ absent : ¬ marked j, cross (a, ⟨j, absent⟩)

theorem unmarked_layer_cross_at_unmarked (marked : J → Prop)
    (cross : A × {j : J // ¬ marked j} → Prop) (a : A) (j : {j : J // ¬ marked j}) :
    unmarkedLayerCross marked cross a j.val ↔ cross (a, j) :=
  ⟨fun ⟨_, edge⟩ => edge, fun edge => ⟨j.property, edge⟩⟩

theorem unmarked_layer_cross_at_marked (marked : J → Prop)
    (cross : A × {j : J // ¬ marked j} → Prop) (a : A) (j : J) (selected : marked j) :
    ¬ unmarkedLayerCross marked cross a j := fun ⟨absent, _⟩ => absent selected

abbrev MarkedRemainderLayerData (A : Type u) {B : Type w} {J : Type z}
    (owner : B → J) (marked : J → Prop) :=
  MarkedSourceHeaderGraph owner marked × (A × {j : J // ¬ marked j} → Prop)

def markedRemainderLayerDecode (leftOwner : A → I) (rightOwner : B → J)
    (marked : J → Prop) (data : MarkedRemainderLayerData A rightOwner marked) :
    MarkedSourceHeaderGraph (Sum.map leftOwner rightOwner) (markedRemainderLayerSources marked) :=
  ⟨⟨sourceHeaderLayerEdges data.fst.val.val (unmarkedLayerCross marked data.snd),
    (header_source_layer_proper_iff leftOwner rightOwner _ _).mpr data.fst.val.property.1,
    (header_source_layer_acyclic_iff leftOwner rightOwner _ _).mpr data.fst.val.property.2⟩, by
      intro head required
      cases head with
      | inl i => exact header_source_layer_left_source leftOwner rightOwner _ _ i
      | inr j =>
        change marked j at required
        rw [header_source_layer_condensation]
        intro predecessor edge
        cases predecessor with
        | inl i =>
          obtain ⟨tail, _, cross⟩ := edge
          exact unmarked_layer_cross_at_marked marked data.snd tail j required cross
        | inr i => exact data.fst.property j required i edge⟩

noncomputable def markedRemainderLayerEncode (leftOwner : A → I) (rightOwner : B → J)
    (marked : J → Prop)
    (graph : MarkedSourceHeaderGraph (Sum.map leftOwner rightOwner) (markedRemainderLayerSources marked)) :
    MarkedRemainderLayerData A rightOwner marked := by
  let layer : SourceHeaderLayerGraph leftOwner rightOwner :=
    ⟨graph.val.val, graph.val.property.1, graph.val.property.2,
      fun i => graph.property (.inl i) True.intro⟩
  let core := (sourceHeaderLayerEncode leftOwner rightOwner layer).fst
  refine (⟨core, ?_⟩, fun pair => graph.val.val (.inl pair.fst) (.inr pair.snd.val))
  intro j required predecessor ⟨tail, owner, edge⟩
  exact graph.property (.inr j) required (.inr predecessor)
    ⟨.inr tail, congrArg Sum.inr owner, edge⟩

theorem marked_remainder_layer_decode_encode (leftOwner : A → I) (rightOwner : B → J)
    (marked : J → Prop)
    (graph : MarkedSourceHeaderGraph (Sum.map leftOwner rightOwner) (markedRemainderLayerSources marked)) :
    markedRemainderLayerDecode leftOwner rightOwner marked
      (markedRemainderLayerEncode leftOwner rightOwner marked graph) = graph := by
  apply Subtype.ext
  apply Subtype.ext
  have cross : unmarkedLayerCross marked
      (fun pair => graph.val.val (.inl pair.fst) (.inr pair.snd.val)) =
        (fun a j => graph.val.val (.inl a) (.inr j)) := by
    funext a j
    apply propext
    constructor
    · exact fun ⟨_, edge⟩ => edge
    · intro edge
      have absent : ¬ marked j := fun selected =>
        graph.property (.inr j) selected (Sum.map leftOwner rightOwner (.inl a)) ⟨.inl a, rfl, edge⟩
      exact ⟨absent, edge⟩
  change sourceHeaderLayerEdges (fun b j => graph.val.val (.inr b) (.inr j))
    (unmarkedLayerCross marked (fun pair => graph.val.val (.inl pair.fst) (.inr pair.snd.val))) = graph.val.val
  rw [cross]
  exact header_source_layer_roundtrip leftOwner rightOwner graph.val.val
    (fun i => graph.property (.inl i) True.intro)

theorem marked_remainder_layer_encode_decode (leftOwner : A → I) (rightOwner : B → J)
    (marked : J → Prop) (data : MarkedRemainderLayerData A rightOwner marked) :
    markedRemainderLayerEncode leftOwner rightOwner marked
      (markedRemainderLayerDecode leftOwner rightOwner marked data) = data := by
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    rfl
  · funext pair
    apply propext
    exact unmarked_layer_cross_at_unmarked marked data.snd pair.fst pair.snd

noncomputable def markedRemainderLayerLabels (leftOwner : A → I) (rightOwner : B → J) (marked : J → Prop) :
    LabelIso (MarkedSourceHeaderGraph (Sum.map leftOwner rightOwner) (markedRemainderLayerSources marked))
      (MarkedRemainderLayerData A rightOwner marked) where
  forward := markedRemainderLayerEncode leftOwner rightOwner marked
  backward := markedRemainderLayerDecode leftOwner rightOwner marked
  left_inverse := marked_remainder_layer_decode_encode leftOwner rightOwner marked
  right_inverse := marked_remainder_layer_encode_decode leftOwner rightOwner marked

noncomputable def markedRemainderCrossListing (tails : FiniteListing A) (heads : FiniteListing J)
    (marked : J → Prop) : FiniteListing (A × {j : J // ¬ marked j} → Prop) :=
  let pairs := productListing tails (subtypeListing heads (fun j => ¬ marked j))
  predicateListing pairs.elements pairs.complete

noncomputable def markedRemainderLayerDataListing (leftTails : FiniteListing A)
    (rightTails : FiniteListing B) (rightHeads : FiniteListing J)
    (rightOwner : B → J) (marked : J → Prop) : FiniteListing (MarkedRemainderLayerData A rightOwner marked) :=
  productListing (markedSourceHeaderGraphListing rightTails rightHeads rightOwner marked)
    (markedRemainderCrossListing leftTails rightHeads marked)

theorem marked_remainder_cross_count (tails : FiniteListing A) (heads : FiniteListing J) (marked : J → Prop) :
    finiteCardinality ⟨markedRemainderCrossListing tails heads marked⟩ =
      2 ^ (tails.elements.length * selectionSize heads.elements (fun j => ¬ marked j)) := by
  have counted := cardinality_predicates (productListing tails (subtypeListing heads (fun j => ¬ marked j)))
    ⟨markedRemainderCrossListing tails heads marked⟩
  rw [show (productListing tails (subtypeListing heads (fun j => ¬ marked j))).elements.length =
    tails.elements.length * (subtypeListing heads (fun j => ¬ marked j)).elements.length
    from listProduct_length _ _, selection_size_listing] at counted
  exact counted

theorem marked_remainder_source_layer_count (leftTails : FiniteListing A) (rightTails : FiniteListing B)
    (leftHeads : FiniteListing I) (rightHeads : FiniteListing J)
    (leftOwner : A → I) (rightOwner : B → J) (marked : J → Prop) :
    finiteCardinality ⟨markedSourceHeaderGraphListing (sumListing leftTails rightTails)
      (sumListing leftHeads rightHeads) (Sum.map leftOwner rightOwner) (markedRemainderLayerSources marked)⟩ =
      finiteCardinality ⟨markedSourceHeaderGraphListing rightTails rightHeads rightOwner marked⟩ *
        2 ^ (leftTails.elements.length * selectionSize rightHeads.elements (fun j => ¬ marked j)) := by
  let labels := markedRemainderLayerLabels leftOwner rightOwner marked
  have moved := cardinality_bijection
    ⟨markedSourceHeaderGraphListing (sumListing leftTails rightTails)
      (sumListing leftHeads rightHeads) (Sum.map leftOwner rightOwner) (markedRemainderLayerSources marked)⟩
    ⟨markedRemainderLayerDataListing leftTails rightTails rightHeads rightOwner marked⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact moved.trans ((cardinality_product
    ⟨markedSourceHeaderGraphListing rightTails rightHeads rightOwner marked⟩
    ⟨markedRemainderCrossListing leftTails rightHeads marked⟩ _).trans
      (congrArg (fun count => finiteCardinality
        ⟨markedSourceHeaderGraphListing rightTails rightHeads rightOwner marked⟩ * count)
          (marked_remainder_cross_count leftTails rightHeads marked)))

end ReducibleFlow.Formal

