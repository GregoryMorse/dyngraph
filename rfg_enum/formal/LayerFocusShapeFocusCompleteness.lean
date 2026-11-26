module
public import LayerFocusShapeCompleteness
public import FocusTreeIsomorphismTransport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- The native shape generator covers every literal acyclic focus map,
with a bijection of its actual nonroot labels preserving the whole map. -/
theorem layer_focus_shape_focus_complete (cones : FiniteListing C) (forest : RootedFocusForest C) :
    ∃ code : LayerFocusShapeCode, code ∈ layerFocusShapeCodes (cones.elements.length + 1) ∧
      ∃ labels : LabelIso (LayerFocusShapeVertex code) C,
        transportForest labels (layerFocusShapeForest code) = forest := by
  obtain ⟨code, generated, ⟨iso⟩⟩ :=
    layer_focus_shape_tree_complete (sumListing unitListing cones) (focusTreeGraft cones forest)
  have length : (sumListing unitListing cones).elements.length = cones.elements.length + 1 := by
    simp only [sumListing, List.length_append, List.length_map, unitListing,
      List.length_cons, List.length_nil]
    omega
  refine ⟨code, length ▸ generated,
    focusTreeIsoNonrootLabels (layerFocusShapeVertexListing code) cones
      (layerFocusShapeForest code) forest iso, ?_⟩
  exact focus_tree_iso_transport_forest (layerFocusShapeVertexListing code) cones
    (layerFocusShapeForest code) forest iso

/-- Two generated shapes whose literal focus maps carry to the same
independent forest are the same code, including every repeated child. -/
theorem layer_focus_shape_focus_representative_unique (cones : FiniteListing C)
    (forest : RootedFocusForest C) (first second : LayerFocusShapeCode)
    (firstGenerated : first ∈ layerFocusShapeCodes (cones.elements.length + 1))
    (secondGenerated : second ∈ layerFocusShapeCodes (cones.elements.length + 1))
    (firstLabels : LabelIso (LayerFocusShapeVertex first) C)
    (secondLabels : LabelIso (LayerFocusShapeVertex second) C)
    (firstCarried : transportForest firstLabels (layerFocusShapeForest first) = forest)
    (secondCarried : transportForest secondLabels (layerFocusShapeForest second) = forest) :
    first = second := by
  let firstIso := focusTreeIsoOfForestLabels (layerFocusShapeVertexListing first) cones
    (layerFocusShapeForest first) forest firstLabels firstCarried
  let secondIso := focusTreeIsoOfForestLabels (layerFocusShapeVertexListing second) cones
    (layerFocusShapeForest second) forest secondLabels secondCarried
  exact layer_focus_shape_generated_iso_unique_size (cones.elements.length + 1)
    first second firstGenerated secondGenerated (firstIso.trans secondIso.symm)

/-- At every cone width, the executable code list contains exactly one
representative of each literal acyclic focus map up to label transport. -/
theorem layer_focus_shape_focus_unique_representative (cones : FiniteListing C)
    (forest : RootedFocusForest C) :
    ∃ code : LayerFocusShapeCode,
      code ∈ layerFocusShapeCodes (cones.elements.length + 1) ∧
      (∃ labels : LabelIso (LayerFocusShapeVertex code) C,
        transportForest labels (layerFocusShapeForest code) = forest) ∧
      ∀ other : LayerFocusShapeCode, other ∈ layerFocusShapeCodes (cones.elements.length + 1) →
        (∃ labels : LabelIso (LayerFocusShapeVertex other) C,
          transportForest labels (layerFocusShapeForest other) = forest) → other = code := by
  obtain ⟨code, generated, labels, carried⟩ := layer_focus_shape_focus_complete cones forest
  refine ⟨code, generated, ⟨labels, carried⟩, ?_⟩
  intro other otherGenerated ⟨otherLabels, otherCarried⟩
  exact layer_focus_shape_focus_representative_unique cones forest other code
    otherGenerated generated otherLabels labels otherCarried carried

end ReducibleFlow.Formal

