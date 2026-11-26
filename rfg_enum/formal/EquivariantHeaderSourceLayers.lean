module
public import CycleEdgeKernelBoundaries
public import HeaderSourceLayerCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z}

def LabelIso.sum (first : LabelIso A A) (second : LabelIso B B) : LabelIso (Sum A B) (Sum A B) where
  forward := Sum.map first.forward second.forward
  backward := Sum.map first.backward second.backward
  left_inverse := by intro v; cases v <;> simp only [Sum.map_inl, Sum.map_inr, first.left_inverse, second.left_inverse]
  right_inverse := by intro v; cases v <;> simp only [Sum.map_inl, Sum.map_inr, first.right_inverse, second.right_inverse]

theorem source_header_layer_invariant_iff (leftTailPermutation : LabelIso A A) (rightTailPermutation : LabelIso B B)
    (leftHeadPermutation : LabelIso I I) (rightHeadPermutation : LabelIso J J)
    (core : B → J → Prop) (cross : A → J → Prop) :
    (∀ tail head, sourceHeaderLayerEdges core cross tail head ↔
      sourceHeaderLayerEdges core cross ((leftTailPermutation.sum rightTailPermutation).forward tail)
        ((leftHeadPermutation.sum rightHeadPermutation).forward head)) ↔
      (∀ b j, core b j ↔ core (rightTailPermutation.forward b) (rightHeadPermutation.forward j)) ∧
      (∀ a j, cross a j ↔ cross (leftTailPermutation.forward a) (rightHeadPermutation.forward j)) := by
  constructor
  · intro invariant
    exact ⟨fun b j => invariant (.inr b) (.inr j), fun a j => invariant (.inl a) (.inr j)⟩
  · intro invariant tail head
    cases tail with
    | inl a =>
      cases head with
      | inl i => exact Iff.rfl
      | inr j => exact invariant.2 a j
    | inr b =>
      cases head with
      | inl i => exact Iff.rfl
      | inr j => exact invariant.1 b j

abbrev EquivariantAcyclicHeaderGraph (owner : B → J)
    (tailPermutation : LabelIso B B) (headPermutation : LabelIso J J) :=
  {graph : AcyclicHeaderGraph owner // ∀ b j, graph.val b j ↔ graph.val (tailPermutation.forward b) (headPermutation.forward j)}

abbrev EquivariantSourceHeaderLayer (leftOwner : A → I) (rightOwner : B → J)
    (leftTailPermutation : LabelIso A A) (rightTailPermutation : LabelIso B B)
    (leftHeadPermutation : LabelIso I I) (rightHeadPermutation : LabelIso J J) :=
  {graph : SourceHeaderLayerGraph leftOwner rightOwner // ∀ tail head, graph.val tail head ↔
    graph.val ((leftTailPermutation.sum rightTailPermutation).forward tail)
      ((leftHeadPermutation.sum rightHeadPermutation).forward head)}

noncomputable def equivariantSourceHeaderLayerEncode (leftOwner : A → I) (rightOwner : B → J)
    (leftTailPermutation : LabelIso A A) (rightTailPermutation : LabelIso B B)
    (leftHeadPermutation : LabelIso I I) (rightHeadPermutation : LabelIso J J)
    (graph : EquivariantSourceHeaderLayer leftOwner rightOwner leftTailPermutation rightTailPermutation
      leftHeadPermutation rightHeadPermutation) :
    EquivariantAcyclicHeaderGraph rightOwner rightTailPermutation rightHeadPermutation ×
      InvariantPredicate (leftTailPermutation.product rightHeadPermutation) :=
  (⟨(sourceHeaderLayerEncode leftOwner rightOwner graph.val).fst,
      fun b j => graph.property (.inr b) (.inr j)⟩,
    ⟨(sourceHeaderLayerEncode leftOwner rightOwner graph.val).snd,
      fun pair => graph.property (.inl pair.fst) (.inr pair.snd)⟩)

def equivariantSourceHeaderLayerDecode (leftOwner : A → I) (rightOwner : B → J)
    (leftTailPermutation : LabelIso A A) (rightTailPermutation : LabelIso B B)
    (leftHeadPermutation : LabelIso I I) (rightHeadPermutation : LabelIso J J)
    (data : EquivariantAcyclicHeaderGraph rightOwner rightTailPermutation rightHeadPermutation ×
      InvariantPredicate (leftTailPermutation.product rightHeadPermutation)) :
    EquivariantSourceHeaderLayer leftOwner rightOwner leftTailPermutation rightTailPermutation
      leftHeadPermutation rightHeadPermutation :=
  ⟨sourceHeaderLayerDecode leftOwner rightOwner (data.fst.val, data.snd.val),
    (source_header_layer_invariant_iff leftTailPermutation rightTailPermutation leftHeadPermutation rightHeadPermutation
      data.fst.val.val (fun a j => data.snd.val (a, j))).mpr
        ⟨data.fst.property, fun a j => data.snd.property (a, j)⟩⟩

theorem equivariant_source_header_layer_decode_encode (leftOwner : A → I) (rightOwner : B → J)
    (leftTailPermutation : LabelIso A A) (rightTailPermutation : LabelIso B B)
    (leftHeadPermutation : LabelIso I I) (rightHeadPermutation : LabelIso J J)
    (graph : EquivariantSourceHeaderLayer leftOwner rightOwner leftTailPermutation rightTailPermutation
      leftHeadPermutation rightHeadPermutation) :
    equivariantSourceHeaderLayerDecode leftOwner rightOwner leftTailPermutation rightTailPermutation
      leftHeadPermutation rightHeadPermutation
      (equivariantSourceHeaderLayerEncode leftOwner rightOwner leftTailPermutation rightTailPermutation
        leftHeadPermutation rightHeadPermutation graph) = graph :=
  Subtype.ext (source_header_layer_decode_encode leftOwner rightOwner graph.val)

theorem equivariant_source_header_layer_encode_decode (leftOwner : A → I) (rightOwner : B → J)
    (leftTailPermutation : LabelIso A A) (rightTailPermutation : LabelIso B B)
    (leftHeadPermutation : LabelIso I I) (rightHeadPermutation : LabelIso J J)
    (data : EquivariantAcyclicHeaderGraph rightOwner rightTailPermutation rightHeadPermutation ×
      InvariantPredicate (leftTailPermutation.product rightHeadPermutation)) :
    equivariantSourceHeaderLayerEncode leftOwner rightOwner leftTailPermutation rightTailPermutation
      leftHeadPermutation rightHeadPermutation
      (equivariantSourceHeaderLayerDecode leftOwner rightOwner leftTailPermutation rightTailPermutation
        leftHeadPermutation rightHeadPermutation data) = data := by
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    rfl
  · apply Subtype.ext
    rfl

noncomputable def equivariantAcyclicHeaderGraphListing (tails : FiniteListing B) (heads : FiniteListing J)
    (owner : B → J) (tailPermutation : LabelIso B B) (headPermutation : LabelIso J J) :
    FiniteListing (EquivariantAcyclicHeaderGraph owner tailPermutation headPermutation) :=
  subtypeListing (acyclicHeaderGraphListing tails heads owner) _

noncomputable def equivariantSourceHeaderLayerListing (leftTails : FiniteListing A) (rightTails : FiniteListing B)
    (leftHeads : FiniteListing I) (rightHeads : FiniteListing J) (leftOwner : A → I) (rightOwner : B → J)
    (leftTailPermutation : LabelIso A A) (rightTailPermutation : LabelIso B B)
    (leftHeadPermutation : LabelIso I I) (rightHeadPermutation : LabelIso J J) :
    FiniteListing (EquivariantSourceHeaderLayer leftOwner rightOwner leftTailPermutation rightTailPermutation
      leftHeadPermutation rightHeadPermutation) :=
  subtypeListing (sourceHeaderLayerListing leftTails rightTails leftHeads rightHeads leftOwner rightOwner) _

theorem equivariant_source_header_layer_count (leftTails : FiniteListing A) (rightTails : FiniteListing B)
    (leftHeads : FiniteListing I) (rightHeads : FiniteListing J) (leftOwner : A → I) (rightOwner : B → J)
    (leftTailPermutation : LabelIso A A) (rightTailPermutation : LabelIso B B)
    (leftHeadPermutation : LabelIso I I) (rightHeadPermutation : LabelIso J J) :
    finiteCardinality ⟨equivariantSourceHeaderLayerListing leftTails rightTails leftHeads rightHeads leftOwner rightOwner
      leftTailPermutation rightTailPermutation leftHeadPermutation rightHeadPermutation⟩ =
      finiteCardinality ⟨equivariantAcyclicHeaderGraphListing rightTails rightHeads rightOwner rightTailPermutation rightHeadPermutation⟩ *
        finiteCardinality ⟨invariantPredicateListing (productListing leftTails rightHeads)
          (leftTailPermutation.product rightHeadPermutation)⟩ := by
  let core := equivariantAcyclicHeaderGraphListing rightTails rightHeads rightOwner rightTailPermutation rightHeadPermutation
  let cross := invariantPredicateListing (productListing leftTails rightHeads) (leftTailPermutation.product rightHeadPermutation)
  let data := productListing core cross
  exact (cardinality_bijection _ ⟨data⟩
    (equivariantSourceHeaderLayerEncode leftOwner rightOwner leftTailPermutation rightTailPermutation leftHeadPermutation rightHeadPermutation)
    (equivariantSourceHeaderLayerDecode leftOwner rightOwner leftTailPermutation rightTailPermutation leftHeadPermutation rightHeadPermutation)
    (equivariant_source_header_layer_decode_encode leftOwner rightOwner leftTailPermutation rightTailPermutation leftHeadPermutation rightHeadPermutation)
    (equivariant_source_header_layer_encode_decode leftOwner rightOwner leftTailPermutation rightTailPermutation leftHeadPermutation rightHeadPermutation)).trans
      (cardinality_product ⟨core⟩ ⟨cross⟩ ⟨data⟩)

end ReducibleFlow.Formal

