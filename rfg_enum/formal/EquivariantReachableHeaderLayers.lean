module
public import EquivariantPoolReachability

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z p
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z} {P : Type p}

theorem reachable_layer_header_invariant_iff (leftTailPermutation : LabelIso A A) (rightTailPermutation : LabelIso B B)
    (leftHeadPermutation : LabelIso I I) (rightHeadPermutation : LabelIso J J)
    (left : A → I → Prop) (right : B → J → Prop) (cross : B → I → Prop) :
    (∀ tail head, reachableLayerHeaderEdges left right cross tail head ↔
      reachableLayerHeaderEdges left right cross ((leftTailPermutation.sum rightTailPermutation).forward tail)
        ((leftHeadPermutation.sum rightHeadPermutation).forward head)) ↔
      (∀ tail head, left tail head ↔ left (leftTailPermutation.forward tail) (leftHeadPermutation.forward head)) ∧
      (∀ tail head, right tail head ↔ right (rightTailPermutation.forward tail) (rightHeadPermutation.forward head)) ∧
      (∀ tail head, cross tail head ↔ cross (rightTailPermutation.forward tail) (leftHeadPermutation.forward head)) := by
  constructor
  · intro invariant
    exact ⟨fun a i => invariant (.inl a) (.inl i), fun b j => invariant (.inr b) (.inr j), fun b i => invariant (.inr b) (.inl i)⟩
  · intro invariant tail head
    cases tail with
    | inl a =>
      cases head with
      | inl i => exact invariant.1 a i
      | inr j => exact Iff.rfl
    | inr b =>
      cases head with
      | inl i => exact invariant.2.2 b i
      | inr j => exact invariant.2.1 b j

theorem left_pool_feeds_invariant_iff (poolPermutation : LabelIso P P)
    (leftHeadPermutation : LabelIso I I) (rightHeadPermutation : LabelIso J J) (feeds : P → I → Prop) :
    (∀ pool head, leftPoolFeeds feeds pool head ↔
      leftPoolFeeds feeds (poolPermutation.forward pool) ((leftHeadPermutation.sum rightHeadPermutation).forward head)) ↔
      (∀ pool head, feeds pool head ↔ feeds (poolPermutation.forward pool) (leftHeadPermutation.forward head)) := by
  constructor
  · intro invariant pool head
    exact invariant pool (.inl head)
  · intro invariant pool head
    cases head with
    | inl head => exact invariant pool head
    | inr head => exact Iff.rfl

abbrev EquivariantReachableHeaderLayerData (leftOwner : A → I) (rightOwner : B → J)
    (leftTailPermutation : LabelIso A A) (rightTailPermutation : LabelIso B B)
    (leftHeadPermutation : LabelIso I I) (rightHeadPermutation : LabelIso J J) (poolPermutation : LabelIso P P) :=
  EquivariantReachablePoolHeaderGraph leftOwner leftTailPermutation leftHeadPermutation poolPermutation ×
    EquivariantAcyclicHeaderGraph rightOwner rightTailPermutation rightHeadPermutation ×
      InvariantPredicate (rightTailPermutation.product leftHeadPermutation)

def eraseEquivariantReachableHeaderLayer (leftOwner : A → I) (rightOwner : B → J)
    (leftTailPermutation : LabelIso A A) (rightTailPermutation : LabelIso B B)
    (leftHeadPermutation : LabelIso I I) (rightHeadPermutation : LabelIso J J) (poolPermutation : LabelIso P P)
    (data : EquivariantReachableHeaderLayerData leftOwner rightOwner leftTailPermutation rightTailPermutation
      leftHeadPermutation rightHeadPermutation poolPermutation) : ReachableHeaderLayerData P leftOwner rightOwner :=
  (⟨data.fst.val.val, data.fst.property⟩, data.snd.fst.val, data.snd.snd.val)

def equivariantReachableHeaderLayerDecode (leftOwner : A → I) (rightOwner : B → J)
    (leftTailPermutation : LabelIso A A) (rightTailPermutation : LabelIso B B)
    (leftHeadPermutation : LabelIso I I) (rightHeadPermutation : LabelIso J J) (poolPermutation : LabelIso P P)
    (data : EquivariantReachableHeaderLayerData leftOwner rightOwner leftTailPermutation rightTailPermutation
      leftHeadPermutation rightHeadPermutation poolPermutation) :
    EquivariantExactPoolHeaderGraph (Sum.map leftOwner rightOwner) (leftTailPermutation.sum rightTailPermutation)
      (leftHeadPermutation.sum rightHeadPermutation) poolPermutation leftSourceRequired :=
  let raw := reachableHeaderLayerDecode leftOwner rightOwner
    (eraseEquivariantReachableHeaderLayer leftOwner rightOwner leftTailPermutation rightTailPermutation
      leftHeadPermutation rightHeadPermutation poolPermutation data)
  ⟨⟨raw.val,
    (reachable_layer_header_invariant_iff leftTailPermutation rightTailPermutation leftHeadPermutation rightHeadPermutation _ _ _).mpr
      ⟨data.fst.val.property.1, data.snd.fst.property, fun b i => data.snd.snd.property (b, i)⟩,
    (left_pool_feeds_invariant_iff poolPermutation leftHeadPermutation rightHeadPermutation _).mpr data.fst.val.property.2⟩,
    raw.property⟩

noncomputable def equivariantReachableHeaderLayerEncode (leftOwner : A → I) (rightOwner : B → J)
    (leftTailPermutation : LabelIso A A) (rightTailPermutation : LabelIso B B)
    (leftHeadPermutation : LabelIso I I) (rightHeadPermutation : LabelIso J J) (poolPermutation : LabelIso P P)
    (graph : EquivariantExactPoolHeaderGraph (Sum.map leftOwner rightOwner) (leftTailPermutation.sum rightTailPermutation)
      (leftHeadPermutation.sum rightHeadPermutation) poolPermutation leftSourceRequired) :
    EquivariantReachableHeaderLayerData leftOwner rightOwner leftTailPermutation rightTailPermutation
      leftHeadPermutation rightHeadPermutation poolPermutation :=
  let raw := reachableHeaderLayerEncode leftOwner rightOwner ⟨graph.val.val, graph.property⟩
  (⟨⟨raw.fst.val,
      (fun a i => graph.val.property.1 (.inl a) (.inl i)),
      (fun pool i => graph.val.property.2 pool (.inl i))⟩, raw.fst.property⟩,
    ⟨raw.snd.fst, fun b j => graph.val.property.1 (.inr b) (.inr j)⟩,
    ⟨raw.snd.snd, fun pair => graph.val.property.1 (.inr pair.fst) (.inl pair.snd)⟩)

theorem equivariant_reachable_header_layer_decode_encode (leftOwner : A → I) (rightOwner : B → J)
    (leftTailPermutation : LabelIso A A) (rightTailPermutation : LabelIso B B)
    (leftHeadPermutation : LabelIso I I) (rightHeadPermutation : LabelIso J J) (poolPermutation : LabelIso P P)
    (graph : EquivariantExactPoolHeaderGraph (Sum.map leftOwner rightOwner) (leftTailPermutation.sum rightTailPermutation)
      (leftHeadPermutation.sum rightHeadPermutation) poolPermutation leftSourceRequired) :
    equivariantReachableHeaderLayerDecode leftOwner rightOwner leftTailPermutation rightTailPermutation
      leftHeadPermutation rightHeadPermutation poolPermutation
      (equivariantReachableHeaderLayerEncode leftOwner rightOwner leftTailPermutation rightTailPermutation
        leftHeadPermutation rightHeadPermutation poolPermutation graph) = graph := by
  apply Subtype.ext
  apply Subtype.ext
  have raw := reachable_header_layer_decode_encode leftOwner rightOwner ⟨graph.val.val, graph.property⟩
  have same := congrArg Subtype.val raw
  exact same

theorem equivariant_reachable_header_layer_encode_decode (leftOwner : A → I) (rightOwner : B → J)
    (leftTailPermutation : LabelIso A A) (rightTailPermutation : LabelIso B B)
    (leftHeadPermutation : LabelIso I I) (rightHeadPermutation : LabelIso J J) (poolPermutation : LabelIso P P)
    (data : EquivariantReachableHeaderLayerData leftOwner rightOwner leftTailPermutation rightTailPermutation
      leftHeadPermutation rightHeadPermutation poolPermutation) :
    equivariantReachableHeaderLayerEncode leftOwner rightOwner leftTailPermutation rightTailPermutation
      leftHeadPermutation rightHeadPermutation poolPermutation
      (equivariantReachableHeaderLayerDecode leftOwner rightOwner leftTailPermutation rightTailPermutation
        leftHeadPermutation rightHeadPermutation poolPermutation data) = data := by
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    rfl
  · apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      rfl

theorem equivariant_reachable_header_layer_graph_count (pools : FiniteListing P)
    (leftTails : FiniteListing A) (rightTails : FiniteListing B) (leftHeads : FiniteListing I) (rightHeads : FiniteListing J)
    (leftOwner : A → I) (rightOwner : B → J)
    (leftTailPermutation : LabelIso A A) (rightTailPermutation : LabelIso B B)
    (leftHeadPermutation : LabelIso I I) (rightHeadPermutation : LabelIso J J) (poolPermutation : LabelIso P P) :
    finiteCardinality ⟨equivariantExactPoolHeaderGraphListing pools (sumListing leftTails rightTails) (sumListing leftHeads rightHeads)
      (Sum.map leftOwner rightOwner) (leftTailPermutation.sum rightTailPermutation)
      (leftHeadPermutation.sum rightHeadPermutation) poolPermutation leftSourceRequired⟩ =
      finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing pools leftTails leftHeads leftOwner
        leftTailPermutation leftHeadPermutation poolPermutation⟩ *
      finiteCardinality ⟨equivariantAcyclicHeaderGraphListing rightTails rightHeads rightOwner rightTailPermutation rightHeadPermutation⟩ *
      finiteCardinality ⟨invariantPredicateListing (productListing rightTails leftHeads) (rightTailPermutation.product leftHeadPermutation)⟩ := by
  let left := equivariantReachablePoolHeaderGraphListing pools leftTails leftHeads leftOwner leftTailPermutation leftHeadPermutation poolPermutation
  let right := equivariantAcyclicHeaderGraphListing rightTails rightHeads rightOwner rightTailPermutation rightHeadPermutation
  let cross := invariantPredicateListing (productListing rightTails leftHeads) (rightTailPermutation.product leftHeadPermutation)
  let listing := productListing left (productListing right cross)
  have counted := cardinality_bijection
    ⟨equivariantExactPoolHeaderGraphListing pools (sumListing leftTails rightTails) (sumListing leftHeads rightHeads)
      (Sum.map leftOwner rightOwner) (leftTailPermutation.sum rightTailPermutation)
      (leftHeadPermutation.sum rightHeadPermutation) poolPermutation leftSourceRequired⟩ ⟨listing⟩
    (equivariantReachableHeaderLayerEncode leftOwner rightOwner leftTailPermutation rightTailPermutation leftHeadPermutation rightHeadPermutation poolPermutation)
    (equivariantReachableHeaderLayerDecode leftOwner rightOwner leftTailPermutation rightTailPermutation leftHeadPermutation rightHeadPermutation poolPermutation)
    (equivariant_reachable_header_layer_decode_encode leftOwner rightOwner leftTailPermutation rightTailPermutation leftHeadPermutation rightHeadPermutation poolPermutation)
    (equivariant_reachable_header_layer_encode_decode leftOwner rightOwner leftTailPermutation rightTailPermutation leftHeadPermutation rightHeadPermutation poolPermutation)
  rw [cardinality_product ⟨left⟩ ⟨productListing right cross⟩,
    cardinality_product ⟨right⟩ ⟨cross⟩] at counted
  exact counted.trans (Nat.mul_assoc _ _ _).symm

end ReducibleFlow.Formal

