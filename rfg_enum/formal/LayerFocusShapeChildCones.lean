module
public import LayerFocusShapeChildPartition
public import SubtreeRestriction

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def layerFocusShapeChildRoot (children : List LayerFocusShapeCode) (index : Fin children.length) :
    LayerFocusShapeTreeVertex (.node children) :=
  .inr (layerFocusShapeChildEmbedding children index (.inl ()))

theorem layer_focus_shape_internal_arc_child_index (children : List LayerFocusShapeCode)
    (first second : LayerFocusShapeVertex (.node children))
    (edge : TreeArc (layerFocusShapeTree (.node children)) (.inr first) (.inr second)) :
    layerFocusShapeVertexChildIndex children first = layerFocusShapeVertexChildIndex children second := by
  have focused := (focus_graft_internal_arc (layerFocusShapeForest (.node children)) first second).mp edge
  have parent := (layer_focus_shape_focus_some (.node children) second first).mp focused
  obtain ⟨firstPath, firstMember⟩ := first
  obtain ⟨secondPath, secondMember⟩ := second
  cases firstPath with
  | nil => exact False.elim (layer_focus_shape_vertex_nonempty (.node children) ⟨[], firstMember⟩ rfl)
  | cons firstIndex firstRest =>
    cases secondPath with
    | nil => exact False.elim (layer_focus_shape_vertex_nonempty (.node children) ⟨[], secondMember⟩ rfl)
    | cons secondIndex secondRest =>
      cases secondRest with
      | nil => cases parent
      | cons next rest =>
        have heads : secondIndex = firstIndex := (List.cons.inj parent).1
        exact Fin.ext heads.symm

theorem layer_focus_shape_internal_path_child_index (children : List LayerFocusShapeCode)
    (first second : LayerFocusShapeVertex (.node children))
    (path : Reach (TreeArc (layerFocusShapeTree (.node children))) (.inr first) (.inr second)) :
    layerFocusShapeVertexChildIndex children first = layerFocusShapeVertexChildIndex children second := by
  have internal := focus_graft_internal_path (layerFocusShapeForest (.node children)) first second path
  clear path
  induction internal with
  | refl => rfl
  | @tail before after route edge ih =>
    exact ih.trans (layer_focus_shape_internal_arc_child_index children before after
      ((focus_graft_internal_arc (layerFocusShapeForest (.node children)) before after).mpr edge))

theorem layer_focus_shape_child_cone_index (children : List LayerFocusShapeCode)
    (index : Fin children.length) (vertex : LayerFocusShapeVertex (.node children)) :
    TreeCone (layerFocusShapeTree (.node children)) (layerFocusShapeChildRoot children index) (.inr vertex) ↔
      layerFocusShapeVertexChildIndex children vertex = index := by
  constructor
  · intro path
    exact (layer_focus_shape_internal_path_child_index children
      (layerFocusShapeChildEmbedding children index (.inl ())) vertex path).symm.trans
        (layer_focus_shape_child_embedding_index children index (.inl ()))
  · intro owner
    have joined := layer_focus_shape_child_join_split children vertex
    cases split : layerFocusShapeChildSplit children vertex with
    | mk actual subvertex =>
      rw [split] at joined
      have actualOwner : actual = index := by
        have tagged := layer_focus_shape_child_embedding_index children actual subvertex
        exact tagged.symm.trans ((congrArg (layerFocusShapeVertexChildIndex children) joined).trans owner)
      cases actualOwner
      have path := reach_map (fun v => Sum.inr (layerFocusShapeChildEmbedding children index v))
        (fun a b arc => (layer_focus_shape_child_embedding_arc children index a b).mpr arc)
        ((layerFocusShapeTree children[index.val]).flow subvertex)
      exact joined ▸ path

/-- Each literal child block is exactly the genuine descendant cone of
that child's root in the independently specified grafted parent tree. -/
theorem layer_focus_shape_child_cone_image (children : List LayerFocusShapeCode)
    (index : Fin children.length) (vertex : LayerFocusShapeTreeVertex (.node children)) :
    TreeCone (layerFocusShapeTree (.node children)) (layerFocusShapeChildRoot children index) vertex ↔
      ∃ subvertex : LayerFocusShapeTreeVertex children[index.val],
        .inr (layerFocusShapeChildEmbedding children index subvertex) = vertex := by
  constructor
  · intro path
    cases vertex with
    | inl root =>
      cases root
      exact False.elim ((focus_graft_path_nonroot (layerFocusShapeForest (.node children)) path
        (by intro impossible; cases impossible)) rfl)
    | inr vertex =>
      have owner := (layer_focus_shape_child_cone_index children index vertex).mp path
      have joined := layer_focus_shape_child_join_split children vertex
      cases split : layerFocusShapeChildSplit children vertex with
      | mk actual subvertex =>
        rw [split] at joined
        have actualOwner : actual = index := by
          have tagged := layer_focus_shape_child_embedding_index children actual subvertex
          exact tagged.symm.trans ((congrArg (layerFocusShapeVertexChildIndex children) joined).trans owner)
        cases actualOwner
        exact ⟨subvertex, congrArg Sum.inr joined⟩
  · intro ⟨subvertex, same⟩
    cases same
    exact reach_map (fun v => Sum.inr (layerFocusShapeChildEmbedding children index v))
      (fun a b arc => (layer_focus_shape_child_embedding_arc children index a b).mpr arc)
      ((layerFocusShapeTree children[index.val]).flow subvertex)

/-- This is a mathematical subtree isomorphism used for classification;
the native whole-cone split/join remains the executable representation. -/
noncomputable def layerFocusShapeSubtreeLabels (children : List LayerFocusShapeCode)
    (index : Fin children.length) :
    LabelIso (LayerFocusShapeTreeVertex children[index.val])
      (SubtreeVertex (layerFocusShapeTree (.node children)) (layerFocusShapeChildRoot children index)) where
  forward vertex := ⟨.inr (layerFocusShapeChildEmbedding children index vertex),
    (layer_focus_shape_child_cone_image children index _).mpr ⟨vertex, rfl⟩⟩
  backward vertex := Classical.choose ((layer_focus_shape_child_cone_image children index vertex.val).mp vertex.property)
  left_inverse vertex := by
    apply layer_focus_shape_child_embedding_injective children index
    exact Sum.inr.inj (Classical.choose_spec ((layer_focus_shape_child_cone_image children index
      (.inr (layerFocusShapeChildEmbedding children index vertex))).mp
        ((layer_focus_shape_child_cone_image children index _).mpr ⟨vertex, rfl⟩)))
  right_inverse vertex := Subtype.ext (Classical.choose_spec
    ((layer_focus_shape_child_cone_image children index vertex.val).mp vertex.property))

theorem layer_focus_shape_subtree_labels_root (children : List LayerFocusShapeCode) (index : Fin children.length) :
    (layerFocusShapeSubtreeLabels children index).forward (.inl ()) =
      subtreeRoot (layerFocusShapeTree (.node children)) (layerFocusShapeChildRoot children index) := rfl

theorem layer_focus_shape_subtree_labels_parent (children : List LayerFocusShapeCode)
    (index : Fin children.length) (vertex : LayerFocusShapeTreeVertex children[index.val]) :
    (layerFocusShapeSubtreeLabels children index).forward ((layerFocusShapeTree children[index.val]).parent vertex) =
      (restrictParentTree (layerFocusShapeTree (.node children)) (layerFocusShapeChildRoot children index)).parent
        ((layerFocusShapeSubtreeLabels children index).forward vertex) := by
  by_cases root : vertex = .inl ()
  · cases root
    exact (subtree_parent_root (layerFocusShapeTree (.node children)) (layerFocusShapeChildRoot children index)).symm
  · have notRoot : ((layerFocusShapeSubtreeLabels children index).forward vertex).val ≠
        layerFocusShapeChildRoot children index := by
      intro same
      exact root (layer_focus_shape_child_embedding_injective children index (Sum.inr.inj same))
    change _ = subtreeParent (layerFocusShapeTree (.node children)) (layerFocusShapeChildRoot children index) _
    rw [subtree_parent_nonroot _ _ _ notRoot]
    apply Subtype.ext
    exact (layer_focus_shape_child_embedding_nonroot_parent children index vertex root).symm

end ReducibleFlow.Formal

