module
public import LayerFocusShapeChildCones
public import RootedParentTreeIsomorphisms

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

abbrev LayerFocusShapeRootChild (children : List LayerFocusShapeCode) :=
  {vertex : LayerFocusShapeTreeVertex (.node children) //
    TreeChild (layerFocusShapeTree (.node children)) (.inl ()) vertex}

def layerFocusShapeRootChildIndex (children : List LayerFocusShapeCode)
    (vertex : LayerFocusShapeRootChild children) : Fin children.length :=
  match image : vertex.val with
  | .inl root => by
    cases root
    exact False.elim (vertex.property.1 image)
  | .inr cone => layerFocusShapeVertexChildIndex children cone

def layerFocusShapeRootChildLabels (children : List LayerFocusShapeCode) :
    LabelIso (Fin children.length) (LayerFocusShapeRootChild children) where
  forward index := ⟨layerFocusShapeChildRoot children index,
    ⟨(by intro impossible; cases impossible), layer_focus_shape_child_embedding_root_parent children index⟩⟩
  backward := layerFocusShapeRootChildIndex children
  left_inverse index := layer_focus_shape_child_embedding_index children index (.inl ())
  right_inverse vertex := by
    obtain ⟨vertex, child⟩ := vertex
    cases vertex with
    | inl root => cases root; exact False.elim (child.1 rfl)
    | inr cone =>
      have up := (focus_graft_root_arc (layerFocusShapeForest (.node children)) cone).mp
        ⟨child.1, child.2.symm⟩
      have size := (layer_focus_shape_focus_none (.node children) cone).mp up
      obtain ⟨path, member⟩ := cone
      cases path with
      | nil => exact False.elim (layer_focus_shape_vertex_nonempty (.node children) ⟨[], member⟩ rfl)
      | cons index rest =>
        have empty : rest = [] := List.length_eq_zero_iff.mp (by
          simp only [List.length_cons] at size
          omega)
        cases empty
        rfl

noncomputable def layerFocusShapeChildSubtreeIso (children : List LayerFocusShapeCode) (index : Fin children.length) :
    RootedParentTreeIso (layerFocusShapeTree children[index.val])
      (restrictParentTree (layerFocusShapeTree (.node children)) (layerFocusShapeChildRoot children index)) where
  labels := layerFocusShapeSubtreeLabels children index
  root := layer_focus_shape_subtree_labels_root children index
  parent := layer_focus_shape_subtree_labels_parent children index

/-- Every literal root-preserving tree isomorphism induces an actual
bijection of root child slots, including repeated isomorphic child trees. -/
def layerFocusShapeChildSlotIso (first second : List LayerFocusShapeCode)
    (iso : RootedParentTreeIso (layerFocusShapeTree (.node first)) (layerFocusShapeTree (.node second))) :
    LabelIso (Fin first.length) (Fin second.length) :=
  (layerFocusShapeRootChildLabels first).trans
    ((rootedParentTreeIsoRootChildLabels iso).trans (layerFocusShapeRootChildLabels second).symm)

theorem layer_focus_shape_child_slot_iso_root (first second : List LayerFocusShapeCode)
    (iso : RootedParentTreeIso (layerFocusShapeTree (.node first)) (layerFocusShapeTree (.node second)))
    (index : Fin first.length) :
    iso.labels.forward (layerFocusShapeChildRoot first index) =
      layerFocusShapeChildRoot second ((layerFocusShapeChildSlotIso first second iso).forward index) :=
  (congrArg Subtype.val ((layerFocusShapeRootChildLabels second).right_inverse
    ((rootedParentTreeIsoRootChildLabels iso).forward ((layerFocusShapeRootChildLabels first).forward index)))).symm

/-- Restricting that isomorphism to each genuine descendant cone yields
a root- and parent-preserving isomorphism of the selected recursive child trees. -/
noncomputable def layerFocusShapeIsomorphismChild (first second : List LayerFocusShapeCode)
    (iso : RootedParentTreeIso (layerFocusShapeTree (.node first)) (layerFocusShapeTree (.node second)))
    (index : Fin first.length) :
    RootedParentTreeIso (layerFocusShapeTree first[index.val])
      (layerFocusShapeTree second[((layerFocusShapeChildSlotIso first second iso).forward index).val]) :=
  (layerFocusShapeChildSubtreeIso first index).trans
    ((rootedParentTreeIsoSubtree iso (layerFocusShapeChildRoot first index)
      (layerFocusShapeChildRoot second ((layerFocusShapeChildSlotIso first second iso).forward index))
      (layer_focus_shape_child_slot_iso_root first second iso index)).trans
        (layerFocusShapeChildSubtreeIso second ((layerFocusShapeChildSlotIso first second iso).forward index)).symm)

theorem layer_focus_shape_isomorphism_child_partition (first second : List LayerFocusShapeCode)
    (iso : RootedParentTreeIso (layerFocusShapeTree (.node first)) (layerFocusShapeTree (.node second))) :
    ∃ slots : LabelIso (Fin first.length) (Fin second.length), ∀ index : Fin first.length,
      Nonempty (RootedParentTreeIso (layerFocusShapeTree first[index.val])
        (layerFocusShapeTree second[(slots.forward index).val])) :=
  ⟨layerFocusShapeChildSlotIso first second iso, fun index =>
    ⟨layerFocusShapeIsomorphismChild first second iso index⟩⟩

end ReducibleFlow.Formal

