module
public import LayerFocusShapeAutomorphismCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

mutual
/-- Native recursive denominator: permute equal child occurrences and
choose one independent actual automorphism inside each child tree. -/
def layerFocusShapeAutomorphismWeight : LayerFocusShapeCode → Nat
  | .node children => layerFocusShapeChildPermutationWeight children * layerFocusShapeChildAutomorphismProduct children

def layerFocusShapeChildAutomorphismProduct : List LayerFocusShapeCode → Nat
  | [] => 1
  | child :: children => layerFocusShapeAutomorphismWeight child * layerFocusShapeChildAutomorphismProduct children
end

def layerFocusShapeNativeLabelMultiplicity (code : LayerFocusShapeCode) : Nat :=
  layerFocusShapeFactorialNumerator code / layerFocusShapeAutomorphismWeight code

theorem layer_focus_shape_child_automorphism_product (children : List LayerFocusShapeCode) :
    layerFocusShapeChildAutomorphismProduct children = (children.map layerFocusShapeAutomorphismWeight).prod := by
  induction children with
  | nil => rfl
  | cons child children ih =>
    simp only [layerFocusShapeChildAutomorphismProduct, List.map_cons, List.prod_cons, ih]

/-- For every generated shape at every size, the native recursion equals
the cardinality of all actual root/parent-preserving tree automorphisms. -/
theorem layer_focus_shape_automorphism_weight_generated (size : Nat) (code : LayerFocusShapeCode)
    (generated : code ∈ layerFocusShapeCodes size) :
    layerFocusShapeAutomorphismWeight code = (layerFocusShapeTreeAutomorphismListing code).elements.length := by
  have all : ∀ size (code : LayerFocusShapeCode), code ∈ layerFocusShapeCodes size →
      layerFocusShapeAutomorphismWeight code = (layerFocusShapeTreeAutomorphismListing code).elements.length := by
    intro size
    induction size using Nat.strongRecOn with
    | ind size ih =>
      intro code generated
      cases size with
      | zero => simp only [layerFocusShapeCodes, List.not_mem_nil] at generated
      | succ size =>
        cases code with
        | node children =>
          rw [layerFocusShapeAutomorphismWeight, layer_focus_shape_child_automorphism_product,
            layer_focus_shape_node_automorphism_count size children generated]
          apply congrArg (fun count => layerFocusShapeChildPermutationWeight children * count)
          apply congrArg List.prod
          apply List.map_congr_left
          intro child member
          have smaller := layer_focus_shape_generated_child size children generated child member
          exact ih (layerFocusShapeSize child) smaller.2 child smaller.1
  exact all size code generated

theorem layer_focus_shape_native_grafted_automorphism_count (size : Nat) (code : LayerFocusShapeCode)
    (generated : code ∈ layerFocusShapeCodes size) :
    layerFocusShapeAutomorphismWeight code =
      (graftedTreeAutomorphismListing (layerFocusShapeVertexListing code) (layerFocusShapeForest code)).elements.length :=
  (layer_focus_shape_automorphism_weight_generated size code generated).trans
    (layer_focus_shape_tree_automorphism_count code)

def layerFocusShapeIdentityAutomorphism (code : LayerFocusShapeCode) : LayerFocusShapeTreeAutomorphism code where
  labels := LabelIso.identity _
  root := rfl
  parent _ := rfl

theorem layer_focus_shape_automorphism_weight_positive (size : Nat) (code : LayerFocusShapeCode)
    (generated : code ∈ layerFocusShapeCodes size) : 0 < layerFocusShapeAutomorphismWeight code := by
  rw [layer_focus_shape_automorphism_weight_generated size code generated]
  exact finite_listing_positive (layerFocusShapeTreeAutomorphismListing code) (layerFocusShapeIdentityAutomorphism code)

/-- The entire four-class factorial/automorphism quotient is now native
on generated shapes, with its exact literal marked-focus count preserved. -/
theorem layer_focus_shape_native_label_multiplicity (size : Nat) (code : LayerFocusShapeCode)
    (generated : code ∈ layerFocusShapeCodes size) :
    layerFocusShapeNativeLabelMultiplicity code =
      focusShapeLabelMultiplicity (layerFocusShapeVertexListing code) (layerFocusShapeForest code) := by
  rw [layer_focus_shape_label_multiplicity_numerator]
  unfold layerFocusShapeNativeLabelMultiplicity
  rw [layer_focus_shape_native_grafted_automorphism_count size code generated]

end ReducibleFlow.Formal

