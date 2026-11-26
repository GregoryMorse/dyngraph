module
public import LayerFocusShapeNodeIsomorphisms
public import LayerFocusShapeUniqueness
public import ColoredLabelPermutations

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

abbrev LayerFocusShapeTreeAutomorphism (code : LayerFocusShapeCode) :=
  RootedParentTreeIso (layerFocusShapeTree code) (layerFocusShapeTree code)

def layerFocusShapeIsoTargetCast {first second third : LayerFocusShapeCode}
    (iso : RootedParentTreeIso (layerFocusShapeTree first) (layerFocusShapeTree second))
    (same : second = third) : RootedParentTreeIso (layerFocusShapeTree first) (layerFocusShapeTree third) :=
  Eq.mp (congrArg (fun code => RootedParentTreeIso (layerFocusShapeTree first) (layerFocusShapeTree code)) same) iso

theorem layer_focus_shape_iso_target_cast_inverse {first second third : LayerFocusShapeCode}
    (iso : RootedParentTreeIso (layerFocusShapeTree first) (layerFocusShapeTree second))
    (same : second = third) :
    layerFocusShapeIsoTargetCast (layerFocusShapeIsoTargetCast iso same) same.symm = iso := by
  cases same
  rfl

theorem layer_focus_shape_node_iso_child_code (size : Nat) (children : List LayerFocusShapeCode)
    (generated : LayerFocusShapeCode.node children ∈ layerFocusShapeCodes (size + 1))
    (data : LayerFocusShapeNodeIsoData children children) (index : Fin children.length) :
    children[(data.slots.forward index).val] = children[index.val] := by
  have first := layer_focus_shape_generated_child size children generated children[index.val]
    (List.mem_of_getElem (h := index.isLt) rfl)
  have second := layer_focus_shape_generated_child size children generated children[(data.slots.forward index).val]
    (List.mem_of_getElem (h := (data.slots.forward index).isLt) rfl)
  exact (layer_focus_shape_generated_isomorphism_unique _ _ first.1 second.1 (data.children index)).symm

abbrev LayerFocusShapeAutomorphismCoordinates (children : List LayerFocusShapeCode) :=
  ColoredPermutation (fun index : Fin children.length => children[index.val]) ×
    (∀ index : Fin children.length, LayerFocusShapeTreeAutomorphism children[index.val])

noncomputable def layerFocusShapeAutomorphismCoordinatesOfData (size : Nat)
    (children : List LayerFocusShapeCode)
    (generated : LayerFocusShapeCode.node children ∈ layerFocusShapeCodes (size + 1))
    (data : LayerFocusShapeNodeIsoData children children) : LayerFocusShapeAutomorphismCoordinates children :=
  (⟨data.slots, layer_focus_shape_node_iso_child_code size children generated data⟩,
    fun index => layerFocusShapeIsoTargetCast (data.children index)
      (layer_focus_shape_node_iso_child_code size children generated data index))

def layerFocusShapeAutomorphismDataOfCoordinates (children : List LayerFocusShapeCode)
    (coordinates : LayerFocusShapeAutomorphismCoordinates children) :
    LayerFocusShapeNodeIsoData children children where
  slots := coordinates.fst.val
  children index := layerFocusShapeIsoTargetCast (coordinates.snd index) (coordinates.fst.property index).symm

theorem layer_focus_shape_automorphism_data_coordinates (size : Nat)
    (children : List LayerFocusShapeCode)
    (generated : LayerFocusShapeCode.node children ∈ layerFocusShapeCodes (size + 1))
    (data : LayerFocusShapeNodeIsoData children children) :
    layerFocusShapeAutomorphismDataOfCoordinates children
      (layerFocusShapeAutomorphismCoordinatesOfData size children generated data) = data := by
  cases data with
  | mk slots childIsos =>
    have same : (fun index => layerFocusShapeIsoTargetCast
        (layerFocusShapeIsoTargetCast (childIsos index)
          (layer_focus_shape_node_iso_child_code size children generated ⟨slots, childIsos⟩ index))
        (layer_focus_shape_node_iso_child_code size children generated ⟨slots, childIsos⟩ index).symm) = childIsos := by
      funext index
      exact layer_focus_shape_iso_target_cast_inverse _ _
    exact congrArg (LayerFocusShapeNodeIsoData.mk slots) same

theorem layer_focus_shape_automorphism_coordinates_data (size : Nat)
    (children : List LayerFocusShapeCode)
    (generated : LayerFocusShapeCode.node children ∈ layerFocusShapeCodes (size + 1))
    (coordinates : LayerFocusShapeAutomorphismCoordinates children) :
    layerFocusShapeAutomorphismCoordinatesOfData size children generated
      (layerFocusShapeAutomorphismDataOfCoordinates children coordinates) = coordinates := by
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · funext index
    change layerFocusShapeIsoTargetCast
      (layerFocusShapeIsoTargetCast (coordinates.snd index) (coordinates.fst.property index).symm)
        (layer_focus_shape_node_iso_child_code size children generated
          (layerFocusShapeAutomorphismDataOfCoordinates children coordinates) index) = coordinates.snd index
    exact layer_focus_shape_iso_target_cast_inverse _ (coordinates.fst.property index).symm

/-- Every actual automorphism of a generated node corresponds bijectively
to a permutation among equal child codes and independent child automorphisms.
Both inverse laws are proved for the literal whole-tree isomorphisms. -/
noncomputable def layerFocusShapeAutomorphismCoordinateLabels (size : Nat)
    (children : List LayerFocusShapeCode)
    (generated : LayerFocusShapeCode.node children ∈ layerFocusShapeCodes (size + 1)) :
    LabelIso (LayerFocusShapeTreeAutomorphism (.node children)) (LayerFocusShapeAutomorphismCoordinates children) :=
  (layerFocusShapeNodeIsomorphismLabels children children).trans {
    forward := layerFocusShapeAutomorphismCoordinatesOfData size children generated
    backward := layerFocusShapeAutomorphismDataOfCoordinates children
    left_inverse := layer_focus_shape_automorphism_data_coordinates size children generated
    right_inverse := layer_focus_shape_automorphism_coordinates_data size children generated }

end ReducibleFlow.Formal

