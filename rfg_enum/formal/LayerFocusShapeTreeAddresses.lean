module
public import LayerFocusShapeChildAddresses

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

abbrev LayerFocusShapeTreeVertex (code : LayerFocusShapeCode) := Sum Unit (LayerFocusShapeVertex code)

abbrev LayerFocusShapeFullAddress (code : LayerFocusShapeCode) :=
  {path : List Nat // path ∈ layerFocusShapeAddresses code}

def layerFocusShapeTree (code : LayerFocusShapeCode) :
    RootedParentTree (LayerFocusShapeTreeVertex code) (.inl ()) :=
  focusTreeGraft (layerFocusShapeVertexListing code) (layerFocusShapeForest code)

def layerFocusShapeTreeAddress (code : LayerFocusShapeCode) : LayerFocusShapeTreeVertex code → List Nat
  | .inl _ => []
  | .inr vertex => vertex.val

theorem layer_focus_shape_tree_address_valid (code : LayerFocusShapeCode)
    (vertex : LayerFocusShapeTreeVertex code) :
    layerFocusShapeTreeAddress code vertex ∈ layerFocusShapeAddresses code := by
  cases vertex with
  | inl root => cases root; exact layer_focus_shape_root_address code
  | inr vertex => exact ((layer_focus_shape_nonroot_addresses code vertex.val).mp vertex.property).1

/-- Native inverse to the code tree's full vertex-address map. -/
def layerFocusShapeTreeVertexOfAddress (code : LayerFocusShapeCode) (path : List Nat)
    (member : path ∈ layerFocusShapeAddresses code) : LayerFocusShapeTreeVertex code :=
  if root : path = [] then .inl ()
  else .inr ⟨path, (layer_focus_shape_nonroot_addresses code path).mpr ⟨member, root⟩⟩

theorem layer_focus_shape_tree_address_of_address (code : LayerFocusShapeCode) (path : List Nat)
    (member : path ∈ layerFocusShapeAddresses code) :
    layerFocusShapeTreeAddress code (layerFocusShapeTreeVertexOfAddress code path member) = path := by
  unfold layerFocusShapeTreeVertexOfAddress
  split
  · exact (by assumption : path = []).symm
  · rfl

theorem layer_focus_shape_tree_vertex_of_address (code : LayerFocusShapeCode)
    (vertex : LayerFocusShapeTreeVertex code) :
    layerFocusShapeTreeVertexOfAddress code (layerFocusShapeTreeAddress code vertex)
      (layer_focus_shape_tree_address_valid code vertex) = vertex := by
  cases vertex with
  | inl root => cases root; rfl
  | inr vertex =>
    exact dite_eq_right (layer_focus_shape_vertex_nonempty code vertex)

def layerFocusShapeTreeAddressLabels (code : LayerFocusShapeCode) :
    LabelIso (LayerFocusShapeTreeVertex code) (LayerFocusShapeFullAddress code) where
  forward vertex := ⟨layerFocusShapeTreeAddress code vertex, layer_focus_shape_tree_address_valid code vertex⟩
  backward address := layerFocusShapeTreeVertexOfAddress code address.val address.property
  left_inverse := layer_focus_shape_tree_vertex_of_address code
  right_inverse address := Subtype.ext (layer_focus_shape_tree_address_of_address code address.val address.property)

theorem layer_focus_shape_tree_address_injective (code : LayerFocusShapeCode) :
    Function.Injective (layerFocusShapeTreeAddress code) := by
  intro first second same
  exact label_iso_injective (layerFocusShapeTreeAddressLabels code) (Subtype.ext same)

theorem layer_focus_shape_tree_address_root (code : LayerFocusShapeCode)
    (vertex : LayerFocusShapeTreeVertex code) :
    layerFocusShapeTreeAddress code vertex = [] ↔ vertex = .inl () := by
  constructor
  · intro same
    exact layer_focus_shape_tree_address_injective code same
  · intro same
    exact same ▸ rfl

/-- Literal parent compatibility with the actual independently specified
grafted tree, including the fixed external root. -/
theorem layer_focus_shape_tree_parent_address (code : LayerFocusShapeCode)
    (vertex : LayerFocusShapeTreeVertex code) :
    layerFocusShapeTreeAddress code ((layerFocusShapeTree code).parent vertex) =
      (layerFocusShapeTreeAddress code vertex).dropLast := by
  cases vertex with
  | inl root => cases root; rfl
  | inr vertex =>
    unfold layerFocusShapeTree focusTreeGraft focusGraftParent layerFocusShapeForest
    unfold layerFocusShapeFocusValue
    dsimp only [RootedFocusForest, layerFocusShapeTreeAddress]
    by_cases empty : vertex.val.dropLast = []
    · simp only [dite_eq_left empty]
      exact empty.symm
    · simp only [dite_eq_right empty]

theorem layer_focus_shape_tree_arc_address (code : LayerFocusShapeCode)
    (first second : LayerFocusShapeTreeVertex code) :
    TreeArc (layerFocusShapeTree code) first second ↔
      layerFocusShapeTreeAddress code second ≠ [] ∧
        layerFocusShapeTreeAddress code first = (layerFocusShapeTreeAddress code second).dropLast := by
  constructor
  · intro ⟨nonroot, parent⟩
    exact ⟨fun empty => nonroot ((layer_focus_shape_tree_address_root code second).mp empty),
      (congrArg (layerFocusShapeTreeAddress code) parent).trans
        (layer_focus_shape_tree_parent_address code second)⟩
  · intro ⟨nonempty, parent⟩
    refine ⟨fun root => nonempty ((layer_focus_shape_tree_address_root code second).mpr root), ?_⟩
    apply layer_focus_shape_tree_address_injective code
    exact parent.trans (layer_focus_shape_tree_parent_address code second).symm

end ReducibleFlow.Formal

