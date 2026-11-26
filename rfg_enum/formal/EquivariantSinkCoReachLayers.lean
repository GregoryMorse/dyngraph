module
public import EquivariantSinkCoReachSupport
public import SinkCoReachLayerCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v w z p
variable {A : Type u} {B : Type v} {I : Type w} {J : Type z} {P : Type p}

theorem co_reach_layer_header_invariant_iff (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J)
    (left : A → I → Prop) (right : B → J → Prop) (cross : A → J → Prop) :
    (∀ tail head, coReachLayerHeaderEdges left right cross tail head ↔
      coReachLayerHeaderEdges left right cross ((leftTail.sum rightTail).forward tail)
        ((leftHead.sum rightHead).forward head)) ↔
      (∀ tail head, left tail head ↔ left (leftTail.forward tail) (leftHead.forward head)) ∧
      (∀ tail head, right tail head ↔ right (rightTail.forward tail) (rightHead.forward head)) ∧
      (∀ tail head, cross tail head ↔ cross (leftTail.forward tail) (rightHead.forward head)) := by
  constructor
  · intro invariant
    exact ⟨fun a i => invariant (.inl a) (.inl i), fun b j => invariant (.inr b) (.inr j),
      fun a j => invariant (.inl a) (.inr j)⟩
  · intro invariant tail head
    cases tail with
    | inl a => cases head with
      | inl i => exact invariant.1 a i
      | inr j => exact invariant.2.2 a j
    | inr b => cases head with
      | inl i => exact Iff.rfl
      | inr j => exact invariant.2.1 b j

theorem co_reach_layer_pool_feeds_invariant_iff (pool : LabelIso P P)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J)
    (left : P → I → Prop) (right : P → J → Prop) :
    (∀ p head, coReachLayerPoolFeeds left right p head ↔
      coReachLayerPoolFeeds left right (pool.forward p) ((leftHead.sum rightHead).forward head)) ↔
      (∀ p head, left p head ↔ left (pool.forward p) (leftHead.forward head)) ∧
      (∀ p head, right p head ↔ right (pool.forward p) (rightHead.forward head)) := by
  constructor
  · intro invariant
    exact ⟨fun p i => invariant p (.inl i), fun p j => invariant p (.inr j)⟩
  · intro invariant p head
    cases head with
    | inl i => exact invariant.1 p i
    | inr j => exact invariant.2 p j

theorem co_reach_remaining_pool_feeds_invariant_iff (pool : LabelIso P P)
    (leftTail : LabelIso A A) (rightHead : LabelIso J J)
    (feeds : P → J → Prop) (cross : A → J → Prop) :
    (∀ p head, coReachRemainingPoolFeeds feeds cross p head ↔
      coReachRemainingPoolFeeds feeds cross ((pool.sum leftTail).forward p) (rightHead.forward head)) ↔
      (∀ p head, feeds p head ↔ feeds (pool.forward p) (rightHead.forward head)) ∧
      (∀ tail head, cross tail head ↔ cross (leftTail.forward tail) (rightHead.forward head)) := by
  constructor
  · intro invariant
    exact ⟨fun p j => invariant (.inl p) j, fun a j => invariant (.inr a) j⟩
  · intro invariant p head
    cases p with
    | inl p => exact invariant.1 p head
    | inr a => exact invariant.2 a head

def coReachLayerLeftSupport (leftHead : LabelIso I I) (rightHead : LabelIso J J) :
    InvariantPredicate (leftHead.sum rightHead) :=
  ⟨leftSourceRequired, fun head => by cases head <;> exact Iff.rfl⟩

abbrev EquivariantCoReachSinkLayerPieces (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (pool : LabelIso P P) :=
  EquivariantCoReachSinkPoolHeaderGraph leftOwner leftTail leftHead pool ×
    EquivariantReachablePoolHeaderGraph rightOwner rightTail rightHead (pool.sum leftTail)

def eraseEquivariantCoReachSinkLayerPieces (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (pool : LabelIso P P)
    (data : EquivariantCoReachSinkLayerPieces leftOwner rightOwner leftTail rightTail leftHead rightHead pool) :
    CoReachSinkLayerPieces P leftOwner rightOwner :=
  (⟨equivariantSinkPoolBase data.fst.val, data.fst.property⟩, ⟨data.snd.val.val, data.snd.property⟩)

def eraseEquivariantSinkCoReachLayer (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (pool : LabelIso P P)
    (graph : EquivariantExactCoReachSinkPoolHeaderGraph (Sum.map leftOwner rightOwner)
      (leftTail.sum rightTail) (leftHead.sum rightHead) pool (coReachLayerLeftSupport leftHead rightHead)) :
    ExactCoReachSinkPoolHeaderGraph P (Sum.map leftOwner rightOwner) leftSourceRequired :=
  ⟨equivariantSinkPoolBase graph.val, graph.property⟩

def equivariantCoReachSinkLayerDecode (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (pool : LabelIso P P)
    (data : EquivariantCoReachSinkLayerPieces leftOwner rightOwner leftTail rightTail leftHead rightHead pool) :
    EquivariantExactCoReachSinkPoolHeaderGraph (Sum.map leftOwner rightOwner)
      (leftTail.sum rightTail) (leftHead.sum rightHead) pool (coReachLayerLeftSupport leftHead rightHead) := by
  let raw := coReachSinkLayerDecode leftOwner rightOwner
    (eraseEquivariantCoReachSinkLayerPieces leftOwner rightOwner leftTail rightTail leftHead rightHead pool data)
  refine ⟨(⟨⟨raw.val.fst.val, ?_, ?_⟩, raw.val.fst.property⟩, ⟨raw.val.snd, ?_⟩), raw.property⟩
  · exact (co_reach_layer_header_invariant_iff leftTail rightTail leftHead rightHead _ _ _).mpr
      ⟨data.fst.val.fst.val.property.1, data.snd.val.property.1,
        fun a j => data.snd.val.property.2 (.inr a) j⟩
  · exact (co_reach_layer_pool_feeds_invariant_iff pool leftHead rightHead _ _).mpr
      ⟨data.fst.val.fst.val.property.2, fun p j => data.snd.val.property.2 (.inl p) j⟩
  · intro tail
    cases tail with
    | inl a => exact data.fst.val.snd.property a
    | inr b => exact Iff.rfl

def equivariantCoReachSinkLayerEncode (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (pool : LabelIso P P)
    (graph : EquivariantExactCoReachSinkPoolHeaderGraph (Sum.map leftOwner rightOwner)
      (leftTail.sum rightTail) (leftHead.sum rightHead) pool (coReachLayerLeftSupport leftHead rightHead)) :
    EquivariantCoReachSinkLayerPieces leftOwner rightOwner leftTail rightTail leftHead rightHead pool := by
  let raw := coReachSinkLayerEncode leftOwner rightOwner
    (eraseEquivariantSinkCoReachLayer leftOwner rightOwner leftTail rightTail leftHead rightHead pool graph)
  refine (⟨(⟨⟨raw.fst.val.fst.val, ?_, ?_⟩, raw.fst.val.fst.property⟩,
    ⟨raw.fst.val.snd, ?_⟩), raw.fst.property⟩, ⟨⟨raw.snd.val, ?_, ?_⟩, raw.snd.property⟩)
  · exact fun a i => graph.val.fst.val.property.1 (.inl a) (.inl i)
  · exact fun p i => graph.val.fst.val.property.2 p (.inl i)
  · exact fun a => graph.val.snd.property (.inl a)
  · exact fun b j => graph.val.fst.val.property.1 (.inr b) (.inr j)
  · apply (co_reach_remaining_pool_feeds_invariant_iff pool leftTail rightHead _ _).mpr
    exact ⟨fun p j => graph.val.fst.val.property.2 p (.inr j),
      fun a j => graph.val.fst.val.property.1 (.inl a) (.inr j)⟩

theorem equivariant_sink_co_reach_layer_decode_encode (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (pool : LabelIso P P)
    (graph : EquivariantExactCoReachSinkPoolHeaderGraph (Sum.map leftOwner rightOwner)
      (leftTail.sum rightTail) (leftHead.sum rightHead) pool (coReachLayerLeftSupport leftHead rightHead)) :
    equivariantCoReachSinkLayerDecode leftOwner rightOwner leftTail rightTail leftHead rightHead pool
      (equivariantCoReachSinkLayerEncode leftOwner rightOwner leftTail rightTail leftHead rightHead pool graph) = graph := by
  have raw := sink_co_reach_layer_decode_encode leftOwner rightOwner
    (eraseEquivariantSinkCoReachLayer leftOwner rightOwner leftTail rightTail leftHead rightHead pool graph)
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun g : ExactCoReachSinkPoolHeaderGraph P (Sum.map leftOwner rightOwner) leftSourceRequired =>
      g.val.fst.val) raw
  · apply Subtype.ext
    exact congrArg (fun g : ExactCoReachSinkPoolHeaderGraph P (Sum.map leftOwner rightOwner) leftSourceRequired =>
      g.val.snd) raw

theorem equivariant_sink_co_reach_layer_encode_decode (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (pool : LabelIso P P)
    (data : EquivariantCoReachSinkLayerPieces leftOwner rightOwner leftTail rightTail leftHead rightHead pool) :
    equivariantCoReachSinkLayerEncode leftOwner rightOwner leftTail rightTail leftHead rightHead pool
      (equivariantCoReachSinkLayerDecode leftOwner rightOwner leftTail rightTail leftHead rightHead pool data) = data := by
  have raw := sink_co_reach_layer_encode_decode leftOwner rightOwner
    (eraseEquivariantCoReachSinkLayerPieces leftOwner rightOwner leftTail rightTail leftHead rightHead pool data)
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun x : CoReachSinkLayerPieces P leftOwner rightOwner => x.fst.val.fst.val) raw
    · apply Subtype.ext
      exact congrArg (fun x : CoReachSinkLayerPieces P leftOwner rightOwner => x.fst.val.snd) raw
  · apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : CoReachSinkLayerPieces P leftOwner rightOwner => x.snd.val) raw

def equivariantSinkCoReachLayerLabels (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (pool : LabelIso P P) :
    LabelIso (EquivariantExactCoReachSinkPoolHeaderGraph (Sum.map leftOwner rightOwner)
      (leftTail.sum rightTail) (leftHead.sum rightHead) pool (coReachLayerLeftSupport leftHead rightHead))
      (EquivariantCoReachSinkLayerPieces leftOwner rightOwner leftTail rightTail leftHead rightHead pool) :=
  ⟨equivariantCoReachSinkLayerEncode leftOwner rightOwner leftTail rightTail leftHead rightHead pool,
    equivariantCoReachSinkLayerDecode leftOwner rightOwner leftTail rightTail leftHead rightHead pool,
    equivariant_sink_co_reach_layer_decode_encode leftOwner rightOwner leftTail rightTail leftHead rightHead pool,
    equivariant_sink_co_reach_layer_encode_decode leftOwner rightOwner leftTail rightTail leftHead rightHead pool⟩

theorem equivariant_sink_co_reach_layer_graph_count (pools : FiniteListing P)
    (leftTails : FiniteListing A) (rightTails : FiniteListing B)
    (leftHeads : FiniteListing I) (rightHeads : FiniteListing J)
    (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (pool : LabelIso P P) :
    finiteCardinality ⟨equivariantExactCoReachSinkPoolHeaderGraphListing pools
      (sumListing leftTails rightTails) (sumListing leftHeads rightHeads) (Sum.map leftOwner rightOwner)
      (leftTail.sum rightTail) (leftHead.sum rightHead) pool (coReachLayerLeftSupport leftHead rightHead)⟩ =
      finiteCardinality ⟨equivariantCoReachSinkPoolHeaderGraphListing pools leftTails leftHeads leftOwner
        leftTail leftHead pool⟩ *
      finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing (sumListing pools leftTails)
        rightTails rightHeads rightOwner rightTail rightHead (pool.sum leftTail)⟩ := by
  let left := equivariantCoReachSinkPoolHeaderGraphListing pools leftTails leftHeads leftOwner leftTail leftHead pool
  let right := equivariantReachablePoolHeaderGraphListing (sumListing pools leftTails) rightTails rightHeads
    rightOwner rightTail rightHead (pool.sum leftTail)
  let labels := equivariantSinkCoReachLayerLabels leftOwner rightOwner leftTail rightTail leftHead rightHead pool
  exact (cardinality_bijection _ ⟨productListing left right⟩ labels.forward labels.backward
    labels.left_inverse labels.right_inverse).trans (cardinality_product ⟨left⟩ ⟨right⟩ _)

end ReducibleFlow.Formal

