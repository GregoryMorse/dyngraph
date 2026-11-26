module
public import LayerFocusShapeAssemblyIso
public import LayerFocusShapeChildOrdering
public import LayerFocusShapeUniqueness

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

open Classical

/-- Every independent finite rooted parent tree has a representative in
the actual native increasing-size code generator. The resulting bijection
preserves the original root and every parent value, for all carrier sizes. -/
theorem layer_focus_shape_tree_complete (vertices : FiniteListing V) (tree : RootedParentTree V h) :
    ∃ code : LayerFocusShapeCode, code ∈ layerFocusShapeCodes vertices.elements.length ∧
      Nonempty (RootedParentTreeIso (layerFocusShapeTree code) tree) := by
  have all : ∀ size (V : Type u) (vertices : FiniteListing V) (root : V) (tree : RootedParentTree V root),
      vertices.elements.length = size →
      ∃ code : LayerFocusShapeCode, code ∈ layerFocusShapeCodes size ∧
        Nonempty (RootedParentTreeIso (layerFocusShapeTree code) tree) := by
    intro size
    induction size using Nat.strongRecOn with
    | ind size ih =>
      intro V vertices root tree count
      let roots := childRootListing vertices tree root
      have childData : ∀ child : SiblingVertex tree root,
          ∃ code : LayerFocusShapeCode,
            code ∈ layerFocusShapeCodes (subtreeListing vertices tree child.val).elements.length ∧
              Nonempty (RootedParentTreeIso (layerFocusShapeTree code) (restrictParentTree tree child.val)) := by
        intro child
        have smaller := rooted_parent_tree_child_subtree_smaller vertices tree child
        exact ih (subtreeListing vertices tree child.val).elements.length (by omega)
          (SubtreeVertex tree child.val) (subtreeListing vertices tree child.val)
          (subtreeRoot tree child.val) (restrictParentTree tree child.val) rfl
      let chosen := fun child : SiblingVertex tree root => Classical.choose (childData child)
      have chosenGenerated : ∀ child : SiblingVertex tree root,
          chosen child ∈ layerFocusShapeCodes (subtreeListing vertices tree child.val).elements.length :=
        fun child => (Classical.choose_spec (childData child)).1
      let chosenIsos := fun child : SiblingVertex tree root =>
        Classical.choice (Classical.choose_spec (childData child)).2
      let children := roots.elements.map chosen
      let ordered := layerFocusShapeOrderChildren (layerFocusShapePool (size - 1)) children
      have support : ∀ child, child ∈ children → child ∈ layerFocusShapePool (size - 1) := by
        intro child member
        obtain ⟨actual, _, same⟩ := List.mem_map.mp member
        cases same
        have exactSize := layer_focus_shape_codes_size _ _ (chosenGenerated actual)
        have smaller := rooted_parent_tree_child_subtree_smaller vertices tree actual
        apply (layer_focus_shape_pool_mem (size - 1) _).mpr
        constructor
        · rw [exactSize]
          exact chosenGenerated actual
        · omega
      let slots := layerFocusShapeWordTargetLabels ordered roots chosen
        (layer_focus_shape_order_children_permutation _ children support).symm
      have childIsos : ∀ index : Fin ordered.length,
          RootedParentTreeIso (layerFocusShapeTree ordered[index.val])
            (restrictParentTree tree (slots.val.forward index).val) := by
        intro index
        have same : chosen (slots.val.forward index) = ordered[index.val] := slots.property index
        have available : RootedParentTreeIso (layerFocusShapeTree (chosen (slots.val.forward index)))
            (restrictParentTree tree (slots.val.forward index).val) := chosenIsos (slots.val.forward index)
        exact Eq.mp (congrArg (fun code : LayerFocusShapeCode =>
          RootedParentTreeIso (layerFocusShapeTree code) (restrictParentTree tree (slots.val.forward index).val)) same)
          available
      let code := LayerFocusShapeCode.node ordered
      let iso := layerFocusShapeAssembleIso ordered vertices tree slots.val childIsos
      have exactSize : layerFocusShapeSize code = size := by
        have equal := bijection_listing_length (layerFocusShapeTreeVertexListing code) vertices
          iso.labels.forward iso.labels.backward iso.labels.left_inverse iso.labels.right_inverse
        rw [layer_focus_shape_tree_vertex_listing_length, count] at equal
        exact equal
      have positive : 0 < size := by
        have positive := finite_listing_positive vertices root
        omega
      have childrenSize : layerFocusShapeChildrenSize ordered = size - 1 := by
        change 1 + layerFocusShapeChildrenSize ordered = size at exactSize
        omega
      have generated : code ∈ layerFocusShapeCodes ((size - 1) + 1) :=
        (layer_focus_shape_codes_node_mem (size - 1) ordered).mpr
          ⟨layer_focus_shape_order_children_ordered _ children, childrenSize⟩
      have recovered : (size - 1) + 1 = size := by omega
      exact ⟨code, recovered ▸ generated, ⟨iso⟩⟩
  exact all vertices.elements.length V vertices h tree rfl

/-- Completeness and the independently proved isomorphism uniqueness
together classify every finite rooted parent tree by exactly one generated
code. No finite-size prefix or graph-realizability oracle is used. -/
theorem layer_focus_shape_tree_unique_representative (vertices : FiniteListing V) (tree : RootedParentTree V h) :
    ∃ code : LayerFocusShapeCode,
      code ∈ layerFocusShapeCodes vertices.elements.length ∧
      Nonempty (RootedParentTreeIso (layerFocusShapeTree code) tree) ∧
      ∀ other : LayerFocusShapeCode, other ∈ layerFocusShapeCodes vertices.elements.length →
        Nonempty (RootedParentTreeIso (layerFocusShapeTree other) tree) → other = code := by
  obtain ⟨code, generated, ⟨represented⟩⟩ := layer_focus_shape_tree_complete vertices tree
  refine ⟨code, generated, ⟨represented⟩, ?_⟩
  intro other otherGenerated ⟨otherRepresented⟩
  exact layer_focus_shape_generated_iso_unique_size vertices.elements.length other code otherGenerated generated
    (otherRepresented.trans represented.symm)

end ReducibleFlow.Formal

