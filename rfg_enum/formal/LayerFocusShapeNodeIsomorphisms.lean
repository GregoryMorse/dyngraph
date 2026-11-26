module
public import LayerFocusShapeAssemblyIso

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v

theorem rooted_parent_tree_iso_ext {V : Type u} {W : Type v} {h : V} {j : W}
    {first : RootedParentTree V h} {second : RootedParentTree W j}
    (left right : RootedParentTreeIso first second)
    (same : ∀ vertex, left.labels.forward vertex = right.labels.forward vertex) : left = right := by
  have labels : left.labels = right.labels := label_iso_ext same
  cases left
  cases right
  cases labels
  rfl

/-- Coordinates of a literal whole-node isomorphism: a bijection of child
slots and a genuine rooted isomorphism at each selected child pair. -/
structure LayerFocusShapeNodeIsoData (first second : List LayerFocusShapeCode) where
  slots : LabelIso (Fin first.length) (Fin second.length)
  children : ∀ index : Fin first.length,
    RootedParentTreeIso (layerFocusShapeTree first[index.val])
      (layerFocusShapeTree second[(slots.forward index).val])

def layerFocusShapeNodeIsoLabels (first second : List LayerFocusShapeCode)
    (data : LayerFocusShapeNodeIsoData first second) :
    LabelIso (LayerFocusShapeTreeVertex (.node first)) (LayerFocusShapeTreeVertex (.node second)) :=
  rootedParentTreeSumLabels ((layerFocusShapeChildPartitionLabels first).trans
    ((fiberwiseLabelIso (fun index => (data.children index).labels)).trans
      ((dependentSigmaReindexLabels data.slots (fun index => LayerFocusShapeTreeVertex second[index.val])).trans
        (layerFocusShapeChildPartitionLabels second).symm)))

theorem layer_focus_shape_node_iso_labels_child (first second : List LayerFocusShapeCode)
    (data : LayerFocusShapeNodeIsoData first second) (index : Fin first.length)
    (vertex : LayerFocusShapeTreeVertex first[index.val]) :
    (layerFocusShapeNodeIsoLabels first second data).forward
      (.inr (layerFocusShapeChildEmbedding first index vertex)) =
        .inr (layerFocusShapeChildEmbedding second (data.slots.forward index)
          ((data.children index).labels.forward vertex)) := by
  exact congrArg (fun payload : LayerFocusShapeChildVertices first =>
    Sum.inr ((layerFocusShapeChildPartitionLabels second).backward
      ((dependentSigmaReindexLabels data.slots (fun index => LayerFocusShapeTreeVertex second[index.val])).forward
        ((fiberwiseLabelIso (fun index => (data.children index).labels)).forward payload))))
    (layer_focus_shape_child_split_join first ⟨index, vertex⟩)

/-- The actual child partition assembles these coordinates into a literal
root/parent-preserving whole-tree isomorphism. -/
def layerFocusShapeNodeIsoAssemble (first second : List LayerFocusShapeCode)
    (data : LayerFocusShapeNodeIsoData first second) :
    RootedParentTreeIso (layerFocusShapeTree (.node first)) (layerFocusShapeTree (.node second)) where
  labels := layerFocusShapeNodeIsoLabels first second data
  root := rfl
  parent vertex := by
    have perChild : ∀ index : Fin first.length, ∀ vertex : LayerFocusShapeTreeVertex first[index.val],
        (layerFocusShapeNodeIsoLabels first second data).forward
          ((layerFocusShapeTree (.node first)).parent (.inr (layerFocusShapeChildEmbedding first index vertex))) =
        (layerFocusShapeTree (.node second)).parent
          ((layerFocusShapeNodeIsoLabels first second data).forward
            (.inr (layerFocusShapeChildEmbedding first index vertex))) := by
      intro index vertex
      by_cases root : vertex = .inl ()
      · cases root
        rw [layer_focus_shape_child_embedding_root_parent, layer_focus_shape_node_iso_labels_child,
          (data.children index).root, layer_focus_shape_child_embedding_root_parent]
        rfl
      · have targetNonroot : (data.children index).labels.forward vertex ≠ .inl () := by
          intro same
          exact root (label_iso_injective (data.children index).labels (same.trans (data.children index).root.symm))
        rw [layer_focus_shape_child_embedding_nonroot_parent first index vertex root,
          layer_focus_shape_node_iso_labels_child, layer_focus_shape_node_iso_labels_child,
          layer_focus_shape_child_embedding_nonroot_parent second _ _ targetNonroot,
          (data.children index).parent vertex]
    cases vertex with
    | inl root => cases root; rfl
    | inr cone =>
      let payload := layerFocusShapeChildSplit first cone
      have paired := perChild payload.fst payload.snd
      exact (congrArg Sum.inr (layer_focus_shape_child_join_split first cone)) ▸ paired

noncomputable def layerFocusShapeNodeIsoRestrict (first second : List LayerFocusShapeCode)
    (iso : RootedParentTreeIso (layerFocusShapeTree (.node first)) (layerFocusShapeTree (.node second))) :
    LayerFocusShapeNodeIsoData first second where
  slots := layerFocusShapeChildSlotIso first second iso
  children := layerFocusShapeIsomorphismChild first second iso

/-- Restriction really carries each embedded child vertex to the embedded
image of that same vertex under its restricted subtree isomorphism. -/
theorem layer_focus_shape_isomorphism_child_image (first second : List LayerFocusShapeCode)
    (iso : RootedParentTreeIso (layerFocusShapeTree (.node first)) (layerFocusShapeTree (.node second)))
    (index : Fin first.length) (vertex : LayerFocusShapeTreeVertex first[index.val]) :
    .inr (layerFocusShapeChildEmbedding second ((layerFocusShapeChildSlotIso first second iso).forward index)
      ((layerFocusShapeIsomorphismChild first second iso index).labels.forward vertex)) =
        iso.labels.forward (.inr (layerFocusShapeChildEmbedding first index vertex)) := by
  exact congrArg Subtype.val ((layerFocusShapeSubtreeLabels second
    ((layerFocusShapeChildSlotIso first second iso).forward index)).right_inverse
      ((rootedParentTreeIsoSubtreeLabels iso (layerFocusShapeChildRoot first index)
        (layerFocusShapeChildRoot second ((layerFocusShapeChildSlotIso first second iso).forward index))
        (layer_focus_shape_child_slot_iso_root first second iso index)).forward
          ((layerFocusShapeSubtreeLabels first index).forward vertex)))

theorem layer_focus_shape_node_iso_assemble_restrict (first second : List LayerFocusShapeCode)
    (iso : RootedParentTreeIso (layerFocusShapeTree (.node first)) (layerFocusShapeTree (.node second))) :
    layerFocusShapeNodeIsoAssemble first second (layerFocusShapeNodeIsoRestrict first second iso) = iso := by
  apply rooted_parent_tree_iso_ext
  intro vertex
  cases vertex with
  | inl root => cases root; exact iso.root.symm
  | inr cone =>
    let payload := layerFocusShapeChildSplit first cone
    have image := (layer_focus_shape_node_iso_labels_child first second
      (layerFocusShapeNodeIsoRestrict first second iso) payload.fst payload.snd).trans
        (layer_focus_shape_isomorphism_child_image first second iso payload.fst payload.snd)
    exact (congrArg Sum.inr (layer_focus_shape_child_join_split first cone)) ▸ image

theorem layer_focus_shape_node_iso_assemble_injective (first second : List LayerFocusShapeCode) :
    Function.Injective (layerFocusShapeNodeIsoAssemble first second) := by
  intro left right same
  cases left with
  | mk leftSlots leftChildren =>
    cases right with
    | mk rightSlots rightChildren =>
      have slots : leftSlots = rightSlots := by
        apply label_iso_ext
        intro index
        have image := congrArg (fun iso => iso.labels.forward
          (.inr (layerFocusShapeChildEmbedding first index (.inl ())))) same
        change (layerFocusShapeNodeIsoLabels first second ⟨leftSlots, leftChildren⟩).forward _ =
          (layerFocusShapeNodeIsoLabels first second ⟨rightSlots, rightChildren⟩).forward _ at image
        rw [layer_focus_shape_node_iso_labels_child, layer_focus_shape_node_iso_labels_child,
          (leftChildren index).root, (rightChildren index).root] at image
        have tagged := congrArg (layerFocusShapeVertexChildIndex second) (Sum.inr.inj image)
        exact tagged
      cases slots
      have children : leftChildren = rightChildren := by
        funext index
        apply rooted_parent_tree_iso_ext
        intro vertex
        have image := congrArg (fun iso => iso.labels.forward
          (.inr (layerFocusShapeChildEmbedding first index vertex))) same
        change (layerFocusShapeNodeIsoLabels first second ⟨leftSlots, leftChildren⟩).forward _ =
          (layerFocusShapeNodeIsoLabels first second ⟨leftSlots, rightChildren⟩).forward _ at image
        rw [layer_focus_shape_node_iso_labels_child, layer_focus_shape_node_iso_labels_child] at image
        exact layer_focus_shape_child_embedding_injective second (leftSlots.forward index) (Sum.inr.inj image)
      cases children
      rfl

theorem layer_focus_shape_node_iso_restrict_assemble (first second : List LayerFocusShapeCode)
    (data : LayerFocusShapeNodeIsoData first second) :
    layerFocusShapeNodeIsoRestrict first second (layerFocusShapeNodeIsoAssemble first second data) = data := by
  apply layer_focus_shape_node_iso_assemble_injective first second
  exact layer_focus_shape_node_iso_assemble_restrict first second (layerFocusShapeNodeIsoAssemble first second data)

/-- Exact inverse maps, with no assumed decomposition law. In particular
this bijection applies to all actual rooted automorphisms of a node code. -/
noncomputable def layerFocusShapeNodeIsomorphismLabels (first second : List LayerFocusShapeCode) :
    LabelIso (RootedParentTreeIso (layerFocusShapeTree (.node first)) (layerFocusShapeTree (.node second)))
      (LayerFocusShapeNodeIsoData first second) where
  forward := layerFocusShapeNodeIsoRestrict first second
  backward := layerFocusShapeNodeIsoAssemble first second
  left_inverse := layer_focus_shape_node_iso_assemble_restrict first second
  right_inverse := layer_focus_shape_node_iso_restrict_assemble first second

end ReducibleFlow.Formal

