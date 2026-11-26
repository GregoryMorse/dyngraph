module
public import LayerFocusShapeAutomorphismCoordinates
public import LayerFocusShapeChildPermutationWeight
public import FocusGraftedAutomorphisms

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def layerFocusShapeTreeAutomorphismFamilyLabels (code : LayerFocusShapeCode) :
    LabelIso (LayerFocusShapeTreeAutomorphism code)
      (GraftedTreeAutomorphismFamily (layerFocusShapeVertexListing code) (layerFocusShapeForest code)) where
  forward iso := ⟨⟨iso.labels, iso.root⟩, iso.parent⟩
  backward iso := ⟨iso.val.val, iso.val.property, iso.property⟩
  left_inverse iso := by cases iso; rfl
  right_inverse iso := by rcases iso with ⟨⟨labels, root⟩, parent⟩; rfl

noncomputable def layerFocusShapeTreeAutomorphismListing (code : LayerFocusShapeCode) :
    FiniteListing (LayerFocusShapeTreeAutomorphism code) :=
  listingFromCover ((graftedTreeAutomorphismListing (layerFocusShapeVertexListing code)
    (layerFocusShapeForest code)).elements.map (layerFocusShapeTreeAutomorphismFamilyLabels code).backward)
    (fun iso => List.mem_map.mpr ⟨(layerFocusShapeTreeAutomorphismFamilyLabels code).forward iso,
      (graftedTreeAutomorphismListing (layerFocusShapeVertexListing code) (layerFocusShapeForest code)).complete _,
      (layerFocusShapeTreeAutomorphismFamilyLabels code).left_inverse iso⟩)

theorem layer_focus_shape_tree_automorphism_count (code : LayerFocusShapeCode) :
    (layerFocusShapeTreeAutomorphismListing code).elements.length =
      (graftedTreeAutomorphismListing (layerFocusShapeVertexListing code) (layerFocusShapeForest code)).elements.length :=
  bijection_listing_length _ _ (layerFocusShapeTreeAutomorphismFamilyLabels code).forward
    (layerFocusShapeTreeAutomorphismFamilyLabels code).backward
    (layerFocusShapeTreeAutomorphismFamilyLabels code).left_inverse
    (layerFocusShapeTreeAutomorphismFamilyLabels code).right_inverse

/-- The proved literal coordinate bijection gives the exact full
automorphism count: permutations of equal child slots times independent
actual child automorphisms. -/
theorem layer_focus_shape_node_automorphism_count (size : Nat) (children : List LayerFocusShapeCode)
    (generated : LayerFocusShapeCode.node children ∈ layerFocusShapeCodes (size + 1)) :
    (layerFocusShapeTreeAutomorphismListing (.node children)).elements.length =
      layerFocusShapeChildPermutationWeight children *
        (children.map (fun child => (layerFocusShapeTreeAutomorphismListing child).elements.length)).prod := by
  let permutations := coloredPermutationListing (finListing children.length)
    (fun index => children[index.val])
  let choices := generalPiListing (finListing children.length)
    (fun index => layerFocusShapeTreeAutomorphismListing children[index.val])
  let coordinates := productListing permutations choices
  let labels := layerFocusShapeAutomorphismCoordinateLabels size children generated
  have counted := bijection_listing_length (layerFocusShapeTreeAutomorphismListing (.node children))
    coordinates labels.forward labels.backward labels.left_inverse labels.right_inverse
  have independent := cardinality_pi_general (finListing children.length)
    (fun index => ⟨layerFocusShapeTreeAutomorphismListing children[index.val]⟩) ⟨choices⟩
  rw [cardinality_from_listing _ choices] at independent
  have listingSizes : ∀ index : Fin children.length,
      finiteCardinality ⟨layerFocusShapeTreeAutomorphismListing children[index.val]⟩ =
        (layerFocusShapeTreeAutomorphismListing children[index.val]).elements.length :=
    fun index => cardinality_from_listing _ _
  have sameSizes : ((finListing children.length).elements.map (fun index =>
      finiteCardinality ⟨layerFocusShapeTreeAutomorphismListing children[index.val]⟩)) =
    ((finListing children.length).elements.map (fun index =>
      (layerFocusShapeTreeAutomorphismListing children[index.val]).elements.length)) := by
    apply List.map_congr_left
    intro index _
    exact listingSizes index
  rw [sameSizes] at independent
  have word : (finListing children.length).elements.map (fun index => children[index.val]) = children := by
    simp only [finListing, List.finRange, List.map_ofFn, Function.comp_def, List.ofFn_getElem]
  change choices.elements.length = ((finListing children.length).elements.map
    ((fun code => (layerFocusShapeTreeAutomorphismListing code).elements.length) ∘
      (fun index => children[index.val]))).prod at independent
  rw [← List.map_map, word] at independent
  exact counted.trans ((listProduct_length permutations.elements choices.elements).trans
    ((congrArg (fun count => count * choices.elements.length)
      (layer_focus_shape_child_permutation_weight children)).trans
        (congrArg (fun count => layerFocusShapeChildPermutationWeight children * count) independent)))

end ReducibleFlow.Formal

