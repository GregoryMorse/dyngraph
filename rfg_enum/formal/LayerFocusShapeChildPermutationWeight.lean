module
public import LayerFocusShapeChildOrdering

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def layerFocusShapeDistinctChildren : List LayerFocusShapeCode → List LayerFocusShapeCode
  | [] => []
  | child :: children =>
    let rest := layerFocusShapeDistinctChildren children
    if child ∈ rest then rest else child :: rest

theorem layer_focus_shape_distinct_children_mem (children : List LayerFocusShapeCode)
    (code : LayerFocusShapeCode) : code ∈ layerFocusShapeDistinctChildren children ↔ code ∈ children := by
  induction children generalizing code with
  | nil => rfl
  | cons child children ih =>
    simp only [layerFocusShapeDistinctChildren]
    split
    · rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun member => member.elim
        (fun same => same ▸ ((ih child).mp (by assumption))) id⟩
    · simp only [List.mem_cons, ih]

theorem layer_focus_shape_distinct_children_nodup (children : List LayerFocusShapeCode) :
    (layerFocusShapeDistinctChildren children).Nodup := by
  induction children with
  | nil => exact List.nodup_nil
  | cons child children ih =>
    simp only [layerFocusShapeDistinctChildren]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption, ih⟩

/-- Native factorial factor for permutations among equal recursive
children. Distinct values are included once; each full multiplicity is kept. -/
def layerFocusShapeChildPermutationWeight (children : List LayerFocusShapeCode) : Nat :=
  ((layerFocusShapeDistinctChildren children).map (fun code =>
    Factorial (children.countP (fun child => decide (child = code))))).prod

abbrev LayerFocusShapeChildClass (children : List LayerFocusShapeCode) :=
  {code : LayerFocusShapeCode // code ∈ children}

def layerFocusShapeChildClassListing (children : List LayerFocusShapeCode) :
    FiniteListing (LayerFocusShapeChildClass children) where
  elements := (layerFocusShapeDistinctChildren children).attach.map (fun code =>
    ⟨code.val, (layer_focus_shape_distinct_children_mem children code.val).mp code.property⟩)
  nodup := by
    have mapped : (((layerFocusShapeDistinctChildren children).attach.map (fun code =>
        (⟨code.val, (layer_focus_shape_distinct_children_mem children code.val).mp code.property⟩ :
          LayerFocusShapeChildClass children))).map Subtype.val).Nodup := by
      simp only [List.map_map, Function.comp_def]
      change ((layerFocusShapeDistinctChildren children).attach.map Subtype.val).Nodup
      rw [List.attach_map_subtype_val]
      exact layer_focus_shape_distinct_children_nodup children
    exact List.Pairwise.of_map Subtype.val
      (fun a b different same => different (congrArg Subtype.val same)) mapped
  complete code := List.mem_map.mpr
    ⟨⟨code.val, (layer_focus_shape_distinct_children_mem children code.val).mpr code.property⟩,
      List.mem_attach _ _, rfl⟩

def layerFocusShapeChildClassTag (children : List LayerFocusShapeCode) (index : Fin children.length) :
    LayerFocusShapeChildClass children :=
  ⟨children[index.val], List.mem_of_getElem (h := index.isLt) rfl⟩

def layerFocusShapeChildClassPermutationLabels (children : List LayerFocusShapeCode) :
    LabelIso (ColoredPermutation (fun index : Fin children.length => children[index.val]))
      (ColoredPermutation (layerFocusShapeChildClassTag children)) where
  forward permutation := ⟨permutation.val, fun index => Subtype.ext (permutation.property index)⟩
  backward permutation := ⟨permutation.val, fun index => congrArg Subtype.val (permutation.property index)⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

def layerFocusShapeChildClassFiberLabels (children : List LayerFocusShapeCode)
    (code : LayerFocusShapeChildClass children) :
    LabelIso (TagFiber (layerFocusShapeChildClassTag children) code)
      (TagFiber (fun index : Fin children.length => children[index.val]) code.val) where
  forward vertex := ⟨vertex.val, congrArg Subtype.val vertex.property⟩
  backward vertex := ⟨vertex.val, Subtype.ext vertex.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

theorem layer_focus_shape_child_class_population (children : List LayerFocusShapeCode)
    (code : LayerFocusShapeChildClass children) :
    (tagFiberListing (finListing children.length) (layerFocusShapeChildClassTag children) code).elements.length =
      children.countP (fun child => decide (child = code.val)) := by
  let labels := layerFocusShapeChildClassFiberLabels children code
  exact (bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (layer_focus_shape_word_population children code.val)

/-- The native multiplicity-factorial product counts the entire literal
child-slot permutation family, for arbitrary child words and all sizes. -/
theorem layer_focus_shape_child_permutation_weight (children : List LayerFocusShapeCode) :
    (coloredPermutationListing (finListing children.length)
      (fun index => children[index.val])).elements.length = layerFocusShapeChildPermutationWeight children := by
  let labels := layerFocusShapeChildClassPermutationLabels children
  have counted := bijection_listing_length
    (coloredPermutationListing (finListing children.length) (fun index => children[index.val]))
    (coloredPermutationListing (finListing children.length) (layerFocusShapeChildClassTag children))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  refine counted.trans ((colored_permutation_factorial_product (finListing children.length)
    (layerFocusShapeChildClassListing children) (layerFocusShapeChildClassTag children)).trans ?_)
  change (((layerFocusShapeChildClassListing children).elements.map (fun code =>
    Factorial (tagFiberListing (finListing children.length) (layerFocusShapeChildClassTag children) code).elements.length)).prod) = _
  have populations : ((layerFocusShapeChildClassListing children).elements.map (fun code =>
      Factorial (tagFiberListing (finListing children.length) (layerFocusShapeChildClassTag children) code).elements.length)) =
    ((layerFocusShapeChildClassListing children).elements.map (fun code =>
      Factorial (children.countP (fun child => decide (child = code.val))))) := by
    apply List.map_congr_left
    intro code _
    rw [layer_focus_shape_child_class_population]
  rw [populations]
  simp only [layerFocusShapeChildClassListing, List.map_map, Function.comp_def]
  change ((layerFocusShapeDistinctChildren children).attach.map (fun code =>
    Factorial (children.countP (fun child => decide (child = code.val))))).prod = _
  change ((layerFocusShapeDistinctChildren children).attach.map
    ((fun code => Factorial (children.countP (fun child => decide (child = code)))) ∘ Subtype.val)).prod = _
  rw [← List.map_map, List.attach_map_subtype_val]
  rfl

end ReducibleFlow.Formal

