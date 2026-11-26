module
public import LayerFocusShapeChildIsomorphisms
public import LayerFocusShapeCanonicalChildren

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def layerFocusShapeTreeVertexListing (code : LayerFocusShapeCode) : FiniteListing (LayerFocusShapeTreeVertex code) :=
  sumListing unitListing (layerFocusShapeVertexListing code)

theorem layer_focus_shape_tree_vertex_listing_length (code : LayerFocusShapeCode) :
    (layerFocusShapeTreeVertexListing code).elements.length = layerFocusShapeSize code := by
  simp only [layerFocusShapeTreeVertexListing, sumListing, List.length_append, List.length_map,
    unitListing, List.length_cons, List.length_nil]
  rw [layer_focus_shape_vertex_listing_length]
  have positive := layer_focus_shape_size_positive code
  omega

theorem layer_focus_shape_tree_iso_size (first second : LayerFocusShapeCode)
    (iso : RootedParentTreeIso (layerFocusShapeTree first) (layerFocusShapeTree second)) :
    layerFocusShapeSize first = layerFocusShapeSize second := by
  have sizes := bijection_listing_length (layerFocusShapeTreeVertexListing first)
    (layerFocusShapeTreeVertexListing second) iso.labels.forward iso.labels.backward
    iso.labels.left_inverse iso.labels.right_inverse
  rw [layer_focus_shape_tree_vertex_listing_length, layer_focus_shape_tree_vertex_listing_length] at sizes
  exact sizes

/-- Generated codes represent distinct actual rooted-tree isomorphism
classes. This is an all-sizes classification uniqueness theorem, not merely
the earlier syntactic duplicate-free enumeration invariant. -/
theorem layer_focus_shape_generated_iso_unique_size (size : Nat) (first second : LayerFocusShapeCode)
    (firstGenerated : first ∈ layerFocusShapeCodes size) (secondGenerated : second ∈ layerFocusShapeCodes size)
    (iso : RootedParentTreeIso (layerFocusShapeTree first) (layerFocusShapeTree second)) : first = second := by
  have all : ∀ size (first second : LayerFocusShapeCode),
      first ∈ layerFocusShapeCodes size → second ∈ layerFocusShapeCodes size →
      RootedParentTreeIso (layerFocusShapeTree first) (layerFocusShapeTree second) → first = second := by
    intro size
    induction size using Nat.strongRecOn with
    | ind size ih =>
      intro first second firstGenerated secondGenerated iso
      cases size with
      | zero => simp only [layerFocusShapeCodes, List.not_mem_nil] at firstGenerated
      | succ size =>
        cases first with
        | node firstChildren =>
          cases second with
          | node secondChildren =>
            let slots := layerFocusShapeChildSlotIso firstChildren secondChildren iso
            have sameChildren : ∀ index : Fin firstChildren.length,
                firstChildren[index.val] = secondChildren[(slots.forward index).val] := by
              intro index
              have firstChild := layer_focus_shape_generated_child size firstChildren firstGenerated
                firstChildren[index.val] (List.mem_of_getElem (h := index.isLt) rfl)
              have secondChild := layer_focus_shape_generated_child size secondChildren secondGenerated
                secondChildren[(slots.forward index).val]
                (List.mem_of_getElem (h := (slots.forward index).isLt) rfl)
              let childIso := layerFocusShapeIsomorphismChild firstChildren secondChildren iso index
              have sameSize := layer_focus_shape_tree_iso_size _ _ childIso
              exact ih (layerFocusShapeSize firstChildren[index.val]) firstChild.2 _ _ firstChild.1
                (by rw [sameSize]; exact secondChild.1) childIso
            have permutation := layer_focus_shape_child_slot_permutation firstChildren secondChildren slots sameChildren
            have firstOrdered := ((layer_focus_shape_codes_node_mem size firstChildren).mp firstGenerated).1
            have secondOrdered := ((layer_focus_shape_codes_node_mem size secondChildren).mp secondGenerated).1
            exact congrArg LayerFocusShapeCode.node (layer_focus_shape_pool_children_perm_unique
              (layerFocusShapePool size) (layer_focus_shape_pool_nodup size) firstChildren secondChildren
              firstOrdered secondOrdered permutation)
  exact all size first second firstGenerated secondGenerated iso

theorem layer_focus_shape_generated_isomorphism_unique (first second : LayerFocusShapeCode)
    (firstGenerated : first ∈ layerFocusShapeCodes (layerFocusShapeSize first))
    (secondGenerated : second ∈ layerFocusShapeCodes (layerFocusShapeSize second))
    (iso : RootedParentTreeIso (layerFocusShapeTree first) (layerFocusShapeTree second)) : first = second := by
  have sameSize := layer_focus_shape_tree_iso_size first second iso
  exact layer_focus_shape_generated_iso_unique_size (layerFocusShapeSize first) first second firstGenerated
    (sameSize.symm ▸ secondGenerated) iso

end ReducibleFlow.Formal

