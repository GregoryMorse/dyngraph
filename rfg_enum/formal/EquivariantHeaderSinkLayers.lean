module
public import EquivariantMarkedSinkHeaderRelabeling
public import FiniteOrbitInventoryKernel

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z}

theorem sink_header_layer_invariant_iff
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J)
    (core : A → I → Prop) (cross : A → J → Prop) :
    (∀ tail head, sinkHeaderLayerEdges core cross tail head ↔
      sinkHeaderLayerEdges core cross ((leftTail.sum rightTail).forward tail)
        ((leftHead.sum rightHead).forward head)) ↔
      (∀ a i, core a i ↔ core (leftTail.forward a) (leftHead.forward i)) ∧
      (∀ a j, cross a j ↔ cross (leftTail.forward a) (rightHead.forward j)) := by
  constructor
  · intro invariant
    exact ⟨fun a i => invariant (.inl a) (.inl i),
      fun a j => invariant (.inl a) (.inr j)⟩
  · intro invariant tail head
    cases tail with
    | inl a =>
      cases head with
      | inl i => exact invariant.1 a i
      | inr j => exact invariant.2 a j
    | inr b =>
      cases head <;> exact Iff.rfl

abbrev EquivariantSinkHeaderLayer (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) :=
  EquivariantMarkedSinkHeaderGraph (Sum.map leftOwner rightOwner)
    rightSinkRequired (leftTail.sum rightTail) (leftHead.sum rightHead)

noncomputable def equivariantSinkHeaderLayerEncode
    (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J)
    (graph : EquivariantSinkHeaderLayer leftOwner rightOwner leftTail rightTail leftHead rightHead) :
    EquivariantAcyclicHeaderGraph leftOwner leftTail leftHead ×
      InvariantPredicate (leftTail.product rightHead) :=
  (⟨(sinkHeaderLayerEncode leftOwner rightOwner graph.val).fst,
      fun a i => graph.property (.inl a) (.inl i)⟩,
    ⟨(sinkHeaderLayerEncode leftOwner rightOwner graph.val).snd,
      fun pair => graph.property (.inl pair.fst) (.inr pair.snd)⟩)

def equivariantSinkHeaderLayerDecode
    (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J)
    (data : EquivariantAcyclicHeaderGraph leftOwner leftTail leftHead ×
      InvariantPredicate (leftTail.product rightHead)) :
    EquivariantSinkHeaderLayer leftOwner rightOwner leftTail rightTail leftHead rightHead :=
  ⟨sinkHeaderLayerDecode leftOwner rightOwner (data.fst.val, data.snd.val),
    (sink_header_layer_invariant_iff leftTail rightTail leftHead rightHead
      data.fst.val.val (fun a j => data.snd.val (a, j))).mpr
        ⟨data.fst.property, fun a j => data.snd.property (a, j)⟩⟩

theorem equivariant_sink_header_layer_decode_encode
    (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J)
    (graph : EquivariantSinkHeaderLayer leftOwner rightOwner leftTail rightTail leftHead rightHead) :
    equivariantSinkHeaderLayerDecode leftOwner rightOwner leftTail rightTail leftHead rightHead
      (equivariantSinkHeaderLayerEncode leftOwner rightOwner leftTail rightTail leftHead rightHead graph) = graph :=
  Subtype.ext (sink_header_layer_decode_encode leftOwner rightOwner graph.val)

theorem equivariant_sink_header_layer_encode_decode
    (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J)
    (data : EquivariantAcyclicHeaderGraph leftOwner leftTail leftHead ×
      InvariantPredicate (leftTail.product rightHead)) :
    equivariantSinkHeaderLayerEncode leftOwner rightOwner leftTail rightTail leftHead rightHead
      (equivariantSinkHeaderLayerDecode leftOwner rightOwner leftTail rightTail leftHead rightHead data) = data := by
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    rfl
  · apply Subtype.ext
    rfl

noncomputable def equivariantSinkHeaderLayerLabels
    (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) :
    LabelIso
      (EquivariantSinkHeaderLayer leftOwner rightOwner leftTail rightTail leftHead rightHead)
      (EquivariantAcyclicHeaderGraph leftOwner leftTail leftHead ×
        InvariantPredicate (leftTail.product rightHead)) where
  forward := equivariantSinkHeaderLayerEncode leftOwner rightOwner leftTail rightTail leftHead rightHead
  backward := equivariantSinkHeaderLayerDecode leftOwner rightOwner leftTail rightTail leftHead rightHead
  left_inverse := equivariant_sink_header_layer_decode_encode leftOwner rightOwner leftTail rightTail leftHead rightHead
  right_inverse := equivariant_sink_header_layer_encode_decode leftOwner rightOwner leftTail rightTail leftHead rightHead

theorem equivariant_sink_header_layer_count
    (leftTails : FiniteListing A) (rightTails : FiniteListing B)
    (leftHeads : FiniteListing I) (rightHeads : FiniteListing J)
    (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) :
    finiteCardinality ⟨equivariantMarkedSinkHeaderGraphListing
      (sumListing leftTails rightTails) (sumListing leftHeads rightHeads)
      (Sum.map leftOwner rightOwner) rightSinkRequired
      (leftTail.sum rightTail) (leftHead.sum rightHead)⟩ =
      finiteCardinality ⟨equivariantAcyclicHeaderGraphListing leftTails leftHeads leftOwner leftTail leftHead⟩ *
        finiteCardinality ⟨invariantPredicateListing (productListing leftTails rightHeads)
          (leftTail.product rightHead)⟩ := by
  let core := equivariantAcyclicHeaderGraphListing leftTails leftHeads leftOwner leftTail leftHead
  let cross := invariantPredicateListing (productListing leftTails rightHeads) (leftTail.product rightHead)
  let data := productListing core cross
  let labels := equivariantSinkHeaderLayerLabels leftOwner rightOwner leftTail rightTail leftHead rightHead
  exact (cardinality_bijection _ ⟨data⟩ labels.forward labels.backward
    labels.left_inverse labels.right_inverse).trans
      (cardinality_product ⟨core⟩ ⟨cross⟩ ⟨data⟩)

theorem equivariant_sink_header_layer_cycle_kernel
    (leftTails : FiniteListing A) (rightTails : FiniteListing B)
    (leftHeads : FiniteListing I) (rightHeads : FiniteListing J)
    (leftOwner : A → I) (rightOwner : B → J)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B)
    (leftHead : LabelIso I I) (rightHead : LabelIso J J) :
    finiteCardinality ⟨equivariantMarkedSinkHeaderGraphListing
      (sumListing leftTails rightTails) (sumListing leftHeads rightHeads)
      (Sum.map leftOwner rightOwner) rightSinkRequired
      (leftTail.sum rightTail) (leftHead.sum rightHead)⟩ =
      finiteCardinality ⟨equivariantAcyclicHeaderGraphListing leftTails leftHeads leftOwner leftTail leftHead⟩ *
        2 ^ PermutationOrbitCrossKernel leftTails rightHeads leftTail rightHead := by
  rw [equivariant_sink_header_layer_count leftTails rightTails leftHeads rightHeads
    leftOwner rightOwner leftTail rightTail leftHead rightHead,
    finite_invariant_cross_edge_kernel leftTails rightHeads leftTail rightHead]

end ReducibleFlow.Formal

