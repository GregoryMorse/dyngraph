module
public import EquivariantPointedCoReachSupportSubtraction
public import EquivariantSinkCoReachLayers
public import PointedCoReachLayerCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v w z p
variable {A : Type u} {B : Type v} {I : Type w} {J : Type z} {P : Type p}

abbrev EquivariantCoReachPointedLayerPieces (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (pool : LabelIso P P) (exit : I) :=
  EquivariantCoReachPointedPoolHeaderGraph leftOwner leftTail leftHead pool exit ×
    EquivariantReachablePoolHeaderGraph rightOwner rightTail rightHead (pool.sum leftTail)

def eraseEquivariantCoReachPointedLayerPieces (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (pool : LabelIso P P) (exit : I)
    (data : EquivariantCoReachPointedLayerPieces leftOwner rightOwner leftTail rightTail leftHead rightHead pool exit) :
    CoReachPointedLayerPieces P leftOwner rightOwner exit :=
  (⟨⟨data.fst.val.val.val, data.fst.val.property⟩, data.fst.property⟩, ⟨data.snd.val.val, data.snd.property⟩)

def eraseEquivariantPointedCoReachLayer (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (pool : LabelIso P P) (exit : I)
    (graph : EquivariantExactCoReachPointedPoolHeaderGraph (Sum.map leftOwner rightOwner)
      (leftTail.sum rightTail) (leftHead.sum rightHead) pool (.inl exit) (coReachLayerLeftSupport leftHead rightHead)) :
    ExactCoReachPointedPoolHeaderGraph P (Sum.map leftOwner rightOwner) (.inl exit) leftSourceRequired :=
  ⟨⟨graph.val.val.val, graph.val.property⟩, graph.property⟩

def equivariantCoReachPointedLayerDecode (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (pool : LabelIso P P) (exit : I)
    (data : EquivariantCoReachPointedLayerPieces leftOwner rightOwner leftTail rightTail leftHead rightHead pool exit) :
    EquivariantExactCoReachPointedPoolHeaderGraph (Sum.map leftOwner rightOwner)
      (leftTail.sum rightTail) (leftHead.sum rightHead) pool (.inl exit) (coReachLayerLeftSupport leftHead rightHead) := by
  let raw := coReachPointedLayerDecode leftOwner rightOwner exit
    (eraseEquivariantCoReachPointedLayerPieces leftOwner rightOwner leftTail rightTail leftHead rightHead pool exit data)
  refine ⟨⟨⟨raw.val.val, ?_, ?_⟩, raw.val.property⟩, raw.property⟩
  · exact (co_reach_layer_header_invariant_iff leftTail rightTail leftHead rightHead _ _ _).mpr
      ⟨data.fst.val.val.property.1, data.snd.val.property.1,
        fun a j => data.snd.val.property.2 (.inr a) j⟩
  · exact (co_reach_layer_pool_feeds_invariant_iff pool leftHead rightHead _ _).mpr
      ⟨data.fst.val.val.property.2, fun p j => data.snd.val.property.2 (.inl p) j⟩

def equivariantCoReachPointedLayerEncode (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (pool : LabelIso P P) (exit : I)
    (graph : EquivariantExactCoReachPointedPoolHeaderGraph (Sum.map leftOwner rightOwner)
      (leftTail.sum rightTail) (leftHead.sum rightHead) pool (.inl exit) (coReachLayerLeftSupport leftHead rightHead)) :
    EquivariantCoReachPointedLayerPieces leftOwner rightOwner leftTail rightTail leftHead rightHead pool exit := by
  let raw := coReachPointedLayerEncode leftOwner rightOwner exit
    (eraseEquivariantPointedCoReachLayer leftOwner rightOwner leftTail rightTail leftHead rightHead pool exit graph)
  refine (⟨⟨⟨raw.fst.val.val, ?_, ?_⟩, raw.fst.val.property⟩, raw.fst.property⟩,
    ⟨⟨raw.snd.val, ?_, ?_⟩, raw.snd.property⟩)
  · exact fun a i => graph.val.val.property.1 (.inl a) (.inl i)
  · exact fun p i => graph.val.val.property.2 p (.inl i)
  · exact fun b j => graph.val.val.property.1 (.inr b) (.inr j)
  · apply (co_reach_remaining_pool_feeds_invariant_iff pool leftTail rightHead _ _).mpr
    exact ⟨fun p j => graph.val.val.property.2 p (.inr j),
      fun a j => graph.val.val.property.1 (.inl a) (.inr j)⟩

theorem equivariant_pointed_co_reach_layer_decode_encode (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (pool : LabelIso P P) (exit : I)
    (graph : EquivariantExactCoReachPointedPoolHeaderGraph (Sum.map leftOwner rightOwner)
      (leftTail.sum rightTail) (leftHead.sum rightHead) pool (.inl exit) (coReachLayerLeftSupport leftHead rightHead)) :
    equivariantCoReachPointedLayerDecode leftOwner rightOwner leftTail rightTail leftHead rightHead pool exit
      (equivariantCoReachPointedLayerEncode leftOwner rightOwner leftTail rightTail leftHead rightHead pool exit graph) = graph := by
  have raw := pointed_co_reach_layer_decode_encode leftOwner rightOwner exit
    (eraseEquivariantPointedCoReachLayer leftOwner rightOwner leftTail rightTail leftHead rightHead pool exit graph)
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun graph : ExactCoReachPointedPoolHeaderGraph P (Sum.map leftOwner rightOwner) (.inl exit) leftSourceRequired =>
    graph.val.val) raw

theorem equivariant_pointed_co_reach_layer_encode_decode (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (pool : LabelIso P P) (exit : I)
    (data : EquivariantCoReachPointedLayerPieces leftOwner rightOwner leftTail rightTail leftHead rightHead pool exit) :
    equivariantCoReachPointedLayerEncode leftOwner rightOwner leftTail rightTail leftHead rightHead pool exit
      (equivariantCoReachPointedLayerDecode leftOwner rightOwner leftTail rightTail leftHead rightHead pool exit data) = data := by
  have raw := pointed_co_reach_layer_encode_decode leftOwner rightOwner exit
    (eraseEquivariantCoReachPointedLayerPieces leftOwner rightOwner leftTail rightTail leftHead rightHead pool exit data)
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun data : CoReachPointedLayerPieces P leftOwner rightOwner exit => data.fst.val.val) raw
  · apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun data : CoReachPointedLayerPieces P leftOwner rightOwner exit => data.snd.val) raw

def equivariantPointedCoReachLayerLabels (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (pool : LabelIso P P) (exit : I) :
    LabelIso (EquivariantExactCoReachPointedPoolHeaderGraph (Sum.map leftOwner rightOwner)
      (leftTail.sum rightTail) (leftHead.sum rightHead) pool (.inl exit) (coReachLayerLeftSupport leftHead rightHead))
      (EquivariantCoReachPointedLayerPieces leftOwner rightOwner leftTail rightTail leftHead rightHead pool exit) :=
  ⟨equivariantCoReachPointedLayerEncode leftOwner rightOwner leftTail rightTail leftHead rightHead pool exit,
    equivariantCoReachPointedLayerDecode leftOwner rightOwner leftTail rightTail leftHead rightHead pool exit,
    equivariant_pointed_co_reach_layer_decode_encode leftOwner rightOwner leftTail rightTail leftHead rightHead pool exit,
    equivariant_pointed_co_reach_layer_encode_decode leftOwner rightOwner leftTail rightTail leftHead rightHead pool exit⟩

theorem equivariant_pointed_co_reach_layer_graph_count (pools : FiniteListing P)
    (leftTails : FiniteListing A) (rightTails : FiniteListing B)
    (leftHeads : FiniteListing I) (rightHeads : FiniteListing J)
    (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) (pool : LabelIso P P) (exit : I) :
    finiteCardinality ⟨equivariantExactCoReachPointedPoolHeaderGraphListing pools
      (sumListing leftTails rightTails) (sumListing leftHeads rightHeads) (Sum.map leftOwner rightOwner)
      (leftTail.sum rightTail) (leftHead.sum rightHead) pool (.inl exit) (coReachLayerLeftSupport leftHead rightHead)⟩ =
      finiteCardinality ⟨equivariantCoReachPointedPoolHeaderGraphListing pools leftTails leftHeads leftOwner
        leftTail leftHead pool exit⟩ *
      finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing (sumListing pools leftTails)
        rightTails rightHeads rightOwner rightTail rightHead (pool.sum leftTail)⟩ := by
  let left := equivariantCoReachPointedPoolHeaderGraphListing pools leftTails leftHeads leftOwner leftTail leftHead pool exit
  let right := equivariantReachablePoolHeaderGraphListing (sumListing pools leftTails) rightTails rightHeads
    rightOwner rightTail rightHead (pool.sum leftTail)
  let labels := equivariantPointedCoReachLayerLabels leftOwner rightOwner leftTail rightTail leftHead rightHead pool exit
  exact (cardinality_bijection _ ⟨productListing left right⟩ labels.forward labels.backward
    labels.left_inverse labels.right_inverse).trans (cardinality_product ⟨left⟩ ⟨right⟩ _)

end ReducibleFlow.Formal

