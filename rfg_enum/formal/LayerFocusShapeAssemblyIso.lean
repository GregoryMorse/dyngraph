module
public import RootedParentTreeChildCoordinates
public import LayerFocusShapeChildIsomorphisms
public import EquivariantPointedDecorationReindexing
public import FiberHistogramRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {W : Type v} {h : V}

def rootedParentTreeSumLabels (labels : LabelIso V W) : LabelIso (Sum Unit V) (Sum Unit W) where
  forward vertex := match vertex with
    | .inl _ => .inl ()
    | .inr v => .inr (labels.forward v)
  backward vertex := match vertex with
    | .inl _ => .inl ()
    | .inr w => .inr (labels.backward w)
  left_inverse := by
    intro vertex
    cases vertex with
    | inl root => cases root; rfl
    | inr v => exact congrArg Sum.inr (labels.left_inverse v)
  right_inverse := by
    intro vertex
    cases vertex with
    | inl root => cases root; rfl
    | inr w => exact congrArg Sum.inr (labels.right_inverse w)

def layerFocusShapeAssemblyChildLabels (children : List LayerFocusShapeCode) (tree : RootedParentTree V h)
    (slots : LabelIso (Fin children.length) (SiblingVertex tree h))
    (childIsos : ∀ index : Fin children.length,
      RootedParentTreeIso (layerFocusShapeTree children[index.val]) (restrictParentTree tree (slots.forward index).val)) :
    LabelIso (LayerFocusShapeVertex (.node children)) (ChildConeDomain tree h) :=
  (layerFocusShapeChildPartitionLabels children).trans
    ((fiberwiseLabelIso (fun index => (childIsos index).labels)).trans
      (dependentSigmaReindexLabels slots (fun child => SubtreeVertex tree child.val)))

/-- The child slot and subtree bijections assemble a bijection onto all
vertices of the independent target tree, with the external root added once. -/
noncomputable def layerFocusShapeAssemblyLabels (children : List LayerFocusShapeCode)
    (vertices : FiniteListing V) (tree : RootedParentTree V h)
    (slots : LabelIso (Fin children.length) (SiblingVertex tree h))
    (childIsos : ∀ index : Fin children.length,
      RootedParentTreeIso (layerFocusShapeTree children[index.val]) (restrictParentTree tree (slots.forward index).val)) :
    LabelIso (LayerFocusShapeTreeVertex (.node children)) V :=
  (rootedParentTreeSumLabels (layerFocusShapeAssemblyChildLabels children tree slots childIsos)).trans
    (rootedParentTreeChildLabels vertices tree)

theorem layer_focus_shape_assembly_labels_root (children : List LayerFocusShapeCode)
    (vertices : FiniteListing V) (tree : RootedParentTree V h)
    (slots : LabelIso (Fin children.length) (SiblingVertex tree h))
    (childIsos : ∀ index : Fin children.length,
      RootedParentTreeIso (layerFocusShapeTree children[index.val]) (restrictParentTree tree (slots.forward index).val)) :
    (layerFocusShapeAssemblyLabels children vertices tree slots childIsos).forward (.inl ()) = h := rfl

theorem layer_focus_shape_assembly_labels_child (children : List LayerFocusShapeCode)
    (vertices : FiniteListing V) (tree : RootedParentTree V h)
    (slots : LabelIso (Fin children.length) (SiblingVertex tree h))
    (childIsos : ∀ index : Fin children.length,
      RootedParentTreeIso (layerFocusShapeTree children[index.val]) (restrictParentTree tree (slots.forward index).val))
    (index : Fin children.length) (vertex : LayerFocusShapeTreeVertex children[index.val]) :
    (layerFocusShapeAssemblyLabels children vertices tree slots childIsos).forward
      (.inr (layerFocusShapeChildEmbedding children index vertex)) = ((childIsos index).labels.forward vertex).val := by
  exact congrArg (fun payload : LayerFocusShapeChildVertices children =>
    rootedParentTreeChildJoin tree (.inr
      ((dependentSigmaReindexLabels slots (fun child => SubtreeVertex tree child.val)).forward
        ((fiberwiseLabelIso (fun index => (childIsos index).labels)).forward payload))))
      (layer_focus_shape_child_split_join children ⟨index, vertex⟩)

/-- Converse to the child-isomorphism restriction theorem: matching
genuine rooted child trees assembles a literal root/parent isomorphism of
the complete node code onto an arbitrary independent finite parent tree. -/
noncomputable def layerFocusShapeAssembleIso (children : List LayerFocusShapeCode)
    (vertices : FiniteListing V) (tree : RootedParentTree V h)
    (slots : LabelIso (Fin children.length) (SiblingVertex tree h))
    (childIsos : ∀ index : Fin children.length,
      RootedParentTreeIso (layerFocusShapeTree children[index.val]) (restrictParentTree tree (slots.forward index).val)) :
    RootedParentTreeIso (layerFocusShapeTree (.node children)) tree where
  labels := layerFocusShapeAssemblyLabels children vertices tree slots childIsos
  root := layer_focus_shape_assembly_labels_root children vertices tree slots childIsos
  parent vertex := by
    have perChild : ∀ index : Fin children.length, ∀ vertex : LayerFocusShapeTreeVertex children[index.val],
        (layerFocusShapeAssemblyLabels children vertices tree slots childIsos).forward
          ((layerFocusShapeTree (.node children)).parent (.inr (layerFocusShapeChildEmbedding children index vertex))) =
        tree.parent ((layerFocusShapeAssemblyLabels children vertices tree slots childIsos).forward
          (.inr (layerFocusShapeChildEmbedding children index vertex))) := by
      intro index vertex
      by_cases root : vertex = .inl ()
      · cases root
        rw [layer_focus_shape_child_embedding_root_parent, layer_focus_shape_assembly_labels_root,
          layer_focus_shape_assembly_labels_child]
        exact ((congrArg (fun vertex : SubtreeVertex tree (slots.forward index).val => tree.parent vertex.val)
          (childIsos index).root).trans (slots.forward index).property.2).symm
      · rw [layer_focus_shape_child_embedding_nonroot_parent children index vertex root,
          layer_focus_shape_assembly_labels_child, layer_focus_shape_assembly_labels_child]
        have targetNonroot : ((childIsos index).labels.forward vertex).val ≠ (slots.forward index).val := by
          intro same
          have targetRoot : (childIsos index).labels.forward vertex = subtreeRoot tree (slots.forward index).val :=
            Subtype.ext same
          exact root (label_iso_injective (childIsos index).labels (targetRoot.trans (childIsos index).root.symm))
        exact (congrArg Subtype.val ((childIsos index).parent vertex)).trans
          (congrArg Subtype.val (subtree_parent_nonroot tree (slots.forward index).val
            ((childIsos index).labels.forward vertex) targetNonroot))
    cases vertex with
    | inl root => cases root; exact tree.root.symm
    | inr cone =>
      let payload := layerFocusShapeChildSplit children cone
      have paired := perChild payload.fst payload.snd
      exact (congrArg Sum.inr (layer_focus_shape_child_join_split children cone)) ▸ paired

end ReducibleFlow.Formal

