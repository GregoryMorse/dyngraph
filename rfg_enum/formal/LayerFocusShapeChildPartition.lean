module
public import LayerFocusShapeTreeAddresses

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

abbrev LayerFocusShapeChildVertices (children : List LayerFocusShapeCode) :=
  Sigma (fun index : Fin children.length => LayerFocusShapeTreeVertex children[index.val])

/-- Prefixing the child-slot index embeds all vertices of that rooted
child subtree, including its root, as actual cone vertices of the parent. -/
def layerFocusShapeChildEmbedding (children : List LayerFocusShapeCode)
    (index : Fin children.length) (vertex : LayerFocusShapeTreeVertex children[index.val]) :
    LayerFocusShapeVertex (.node children) :=
  ⟨index.val :: layerFocusShapeTreeAddress children[index.val] vertex,
    (layer_focus_shape_indexed_child_address children index _).mpr
      (layer_focus_shape_tree_address_valid _ vertex)⟩

def layerFocusShapeChildSplit (children : List LayerFocusShapeCode)
    (vertex : LayerFocusShapeVertex (.node children)) : LayerFocusShapeChildVertices children :=
  ⟨layerFocusShapeVertexChildIndex children vertex,
    layerFocusShapeTreeVertexOfAddress _ vertex.val.tail (layer_focus_shape_vertex_child_path children vertex)⟩

def layerFocusShapeChildJoin (children : List LayerFocusShapeCode)
    (vertex : LayerFocusShapeChildVertices children) : LayerFocusShapeVertex (.node children) :=
  layerFocusShapeChildEmbedding children vertex.fst vertex.snd

theorem layer_focus_shape_child_join_split (children : List LayerFocusShapeCode)
    (vertex : LayerFocusShapeVertex (.node children)) :
    layerFocusShapeChildJoin children (layerFocusShapeChildSplit children vertex) = vertex := by
  apply Subtype.ext
  have tail := layer_focus_shape_tree_address_of_address
    children[(layerFocusShapeVertexChildIndex children vertex).val] vertex.val.tail
    (layer_focus_shape_vertex_child_path children vertex)
  exact (congrArg (fun path => vertex.val.head
    (layer_focus_shape_vertex_nonempty (.node children) vertex) :: path) tail).trans
      (List.cons_head_tail (layer_focus_shape_vertex_nonempty (.node children) vertex))

theorem layer_focus_shape_child_split_join (children : List LayerFocusShapeCode)
    (vertex : LayerFocusShapeChildVertices children) :
    layerFocusShapeChildSplit children (layerFocusShapeChildJoin children vertex) = vertex := by
  obtain ⟨index, vertex⟩ := vertex
  exact congrArg (Sigma.mk index) (layer_focus_shape_tree_vertex_of_address children[index.val] vertex)

/-- Complete literal root-child partition. No choice of representatives
or assumed subtree completeness is used in either direction. -/
def layerFocusShapeChildPartitionLabels (children : List LayerFocusShapeCode) :
    LabelIso (LayerFocusShapeVertex (.node children)) (LayerFocusShapeChildVertices children) where
  forward := layerFocusShapeChildSplit children
  backward := layerFocusShapeChildJoin children
  left_inverse := layer_focus_shape_child_join_split children
  right_inverse := layer_focus_shape_child_split_join children

theorem layer_focus_shape_child_embedding_address (children : List LayerFocusShapeCode)
    (index : Fin children.length) (vertex : LayerFocusShapeTreeVertex children[index.val]) :
    (layerFocusShapeChildEmbedding children index vertex).val =
      index.val :: layerFocusShapeTreeAddress children[index.val] vertex := rfl

theorem layer_focus_shape_child_embedding_index (children : List LayerFocusShapeCode)
    (index : Fin children.length) (vertex : LayerFocusShapeTreeVertex children[index.val]) :
    layerFocusShapeVertexChildIndex children (layerFocusShapeChildEmbedding children index vertex) = index :=
  Fin.ext rfl

theorem layer_focus_shape_child_embedding_injective (children : List LayerFocusShapeCode)
    (index : Fin children.length) : Function.Injective (layerFocusShapeChildEmbedding children index) := by
  intro first second same
  have paths := (List.cons.inj (congrArg Subtype.val same)).2
  exact layer_focus_shape_tree_address_injective children[index.val] paths

/-- The induced tree arcs of each literal child block are exactly the
child tree's arcs. The child root's arc to the external parent is excluded. -/
theorem layer_focus_shape_child_embedding_arc (children : List LayerFocusShapeCode)
    (index : Fin children.length) (first second : LayerFocusShapeTreeVertex children[index.val]) :
    TreeArc (layerFocusShapeTree (.node children))
      (.inr (layerFocusShapeChildEmbedding children index first))
      (.inr (layerFocusShapeChildEmbedding children index second)) ↔
      TreeArc (layerFocusShapeTree children[index.val]) first second := by
  rw [layer_focus_shape_tree_arc_address, layer_focus_shape_tree_arc_address]
  change (index.val :: layerFocusShapeTreeAddress children[index.val] second ≠ [] ∧
      index.val :: layerFocusShapeTreeAddress children[index.val] first =
        (index.val :: layerFocusShapeTreeAddress children[index.val] second).dropLast) ↔ _
  by_cases root : layerFocusShapeTreeAddress children[index.val] second = []
  · simp [root]
  · rw [List.dropLast_cons_of_ne_nil root]
    constructor
    · intro ⟨_, same⟩
      exact ⟨root, (List.cons.inj same).2⟩
    · intro ⟨_, same⟩
      exact ⟨List.cons_ne_nil _ _, congrArg (List.cons index.val) same⟩

theorem layer_focus_shape_child_embedding_nonroot_parent (children : List LayerFocusShapeCode)
    (index : Fin children.length) (vertex : LayerFocusShapeTreeVertex children[index.val])
    (nonroot : vertex ≠ .inl ()) :
    (layerFocusShapeTree (.node children)).parent (.inr (layerFocusShapeChildEmbedding children index vertex)) =
      .inr (layerFocusShapeChildEmbedding children index ((layerFocusShapeTree children[index.val]).parent vertex)) := by
  have nonempty : layerFocusShapeTreeAddress children[index.val] vertex ≠ [] :=
    fun empty => nonroot ((layer_focus_shape_tree_address_root _ vertex).mp empty)
  apply layer_focus_shape_tree_address_injective (.node children)
  rw [layer_focus_shape_tree_parent_address]
  change (index.val :: layerFocusShapeTreeAddress children[index.val] vertex).dropLast =
    index.val :: layerFocusShapeTreeAddress children[index.val]
      ((layerFocusShapeTree children[index.val]).parent vertex)
  rw [List.dropLast_cons_of_ne_nil nonempty, layer_focus_shape_tree_parent_address]

theorem layer_focus_shape_child_embedding_root_parent (children : List LayerFocusShapeCode)
    (index : Fin children.length) :
    (layerFocusShapeTree (.node children)).parent
      (.inr (layerFocusShapeChildEmbedding children index (.inl ()))) = .inl () := by
  apply layer_focus_shape_tree_address_injective (.node children)
  rw [layer_focus_shape_tree_parent_address]
  rfl

end ReducibleFlow.Formal

