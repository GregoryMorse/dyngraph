module
public import LayerFocusShapeClasses
public import LayerFocusShapeEnumeration

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

variable {F : Type}

/-- A recursive rooted-tree code is realized directly as the complete
cone listing and acyclic focus map consumed by the genuine memo engine. -/
def layerRefinedProductionShapeRootQuery (code : LayerFocusShapeCode)
    (physical : Nat) (returnPresent : Bool) (key : Nat × Nat × Bool)
    (histogram : LayerRefinedProductionClasses) : Int :=
  layerRefinedProductionPrunedMemoRootPhysicalQuery (layerFocusShapeVertexListing code)
    (layerFocusShapeFocusValue code) physical returnPresent key histogram

def layerRefinedProductionShapeMaskedQuery (code : LayerFocusShapeCode)
    (allowed up : List Nat → Bool) (physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : Int :=
  layerRefinedProductionMaskedRootQuery (layerFocusShapeVertexListing code)
    (layerFocusShapeFocusValue code) (fun vertex => allowed vertex.val) (fun vertex => up vertex.val)
    physical returnPresent key histogram

/-- The generated shape-code loop already calls the native pruned memo
query once per emitted code. Classification and native automorphism weights
are proved in the shape-completeness and shape-weight modules. -/
def layerRefinedProductionGeneratedShapeQueries (cones : Nat)
    (allowed up : List Nat → Bool) (physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    List (LayerFocusShapeCode × Int) :=
  (layerFocusShapeCodes (cones + 1)).map (fun code =>
    (code, layerRefinedProductionShapeMaskedQuery code allowed up physical returnPresent key histogram))

theorem layer_refined_production_generated_shape_query_member (cones : Nat)
    (allowed up : List Nat → Bool) (physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses)
    (entry : LayerFocusShapeCode × Int)
    (member : entry ∈ layerRefinedProductionGeneratedShapeQueries cones allowed up physical returnPresent key histogram) :
    (layerFocusShapeVertexListing entry.fst).elements.length = cones ∧
      entry.snd = layerRefinedProductionShapeMaskedQuery entry.fst allowed up physical returnPresent key histogram := by
  obtain ⟨code, generated, same⟩ := List.mem_map.mp member
  have exactSize := layer_focus_shape_codes_size (cones + 1) code generated
  cases same
  constructor
  · rw [layer_focus_shape_vertex_listing_length, exactSize]
    omega
  · rfl

theorem layer_refined_production_generated_shape_queries_nodup (cones : Nat)
    (allowed up : List Nat → Bool) (physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    (layerRefinedProductionGeneratedShapeQueries cones allowed up physical returnPresent key histogram).Nodup :=
  List.Pairwise.map _ (fun _ _ different same => different (congrArg Prod.fst same))
    (layer_focus_shape_codes_nodup (cones + 1))

theorem layer_refined_production_shape_fixed_focus (code : LayerFocusShapeCode)
    (frees : FiniteListing F) (allowed : List Nat → Bool) (ret : Option F)
    (portals : ∀ vertex : LayerFocusShapeVertex code, ¬ allowed vertex.val = true →
      ∃ child : LayerFocusShapeVertex code, child.val.dropLast = vertex.val)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    layerRefinedProductionShapeRootQuery code (frees.elements.length - bitValue ret.isSome)
      ret.isSome key histogram =
    fixedFocusAssemblyPhysicalRefinedTable (layerFocusShapeVertexListing code) frees
      (layerFocusShapeForest code) (fun vertex => allowed vertex.val = true) ret key
      (layerRefinedProductionClassHistogram histogram) := by
  exact layer_refined_production_encoded_physical_fixed_focus (layerFocusShapeVertexListing code) frees
    (layerFocusShapeForest code) (fun vertex => allowed vertex.val = true) ret
    (fun vertex forbidden => by
      obtain ⟨child, parent⟩ := portals vertex forbidden
      exact ⟨child, (layer_focus_shape_focus_some code child vertex).mpr parent⟩) key histogram

open Classical

theorem layer_refined_production_shape_masked_spec (code : LayerFocusShapeCode)
    (allowed up : List Nat → Bool) (physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    layerRefinedProductionShapeMaskedQuery code allowed up physical returnPresent key histogram =
      if (∀ vertex : LayerFocusShapeVertex code, ¬ allowed vertex.val = true →
          ∃ child : LayerFocusShapeVertex code, child.val.dropLast = vertex.val) then
        if (fun vertex : LayerFocusShapeVertex code => vertex.val.length = 1) =
            (fun vertex => up vertex.val = true) then
          layerRefinedProductionShapeRootQuery code physical returnPresent key histogram
        else 0
      else 0 := by
  unfold layerRefinedProductionShapeMaskedQuery
  rw [layer_refined_production_masked_query_spec]
  have portals : (∀ vertex : LayerFocusShapeVertex code, ¬ allowed vertex.val = true →
      ∃ child : LayerFocusShapeVertex code, layerFocusShapeFocusValue code child = some vertex) ↔
      (∀ vertex : LayerFocusShapeVertex code, ¬ allowed vertex.val = true →
        ∃ child : LayerFocusShapeVertex code, child.val.dropLast = vertex.val) := by
    simp only [← layer_focus_shape_focus_some code]
    rfl
  have exits : (fun vertex : LayerFocusShapeVertex code => layerFocusShapeFocusValue code vertex = none) =
      (fun vertex => vertex.val.length = 1) :=
    funext (fun vertex => propext (layer_focus_shape_focus_none code vertex))
  simp only [portals, exits]
  rfl

/-- The exact integer mass of every marked labeling of the represented
shape uses its native factorial numerator and one native masked memo query.
The literal count is retained here; ShapeWeight proves the native denominator bridge. -/
theorem layer_refined_production_shape_marked_query (code : LayerFocusShapeCode)
    (frees : FiniteListing F) (allowed up : List Nat → Bool) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    ((focusMarkedShapeListing (layerFocusShapeVertexListing code)
      (layerFocusShapeForest code) (layerFocusShapeClassTag code)).elements.map (fun forest =>
        layerRefinedProductionMaskedRootQuery (layerFocusShapeVertexListing code) forest.val.val
          (fun vertex => allowed vertex.val) (fun vertex => up vertex.val)
          (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram)).sum =
      (layerFocusShapeFactorialNumerator code /
        (graftedTreeAutomorphismListing (layerFocusShapeVertexListing code)
          (layerFocusShapeForest code)).elements.length : Nat) *
        layerRefinedProductionShapeMaskedQuery code allowed up
          (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram := by
  let base : FocusMarkedShapeFamily (layerFocusShapeForest code) (layerFocusShapeClassTag code) :=
    ⟨layerFocusShapeForest code, ⟨⟨LabelIso.identity _, transport_forest_identity _⟩,
      fun vertex => (layer_focus_shape_class_tag code vertex).symm⟩⟩
  have same : ∀ tag, (tagFiberListing (layerFocusShapeVertexListing code)
      (focusChartTag (layerFocusShapeForest code)) tag).elements.length =
      (tagFiberListing (layerFocusShapeVertexListing code) (layerFocusShapeClassTag code) tag).elements.length := by
    have tags := funext (layer_focus_shape_class_tag code)
    intro tag
    rw [tags]
  have exactCount := layer_refined_production_marked_shape_query_factorial
    (layerFocusShapeVertexListing code) frees (layerFocusShapeForest code) (layerFocusShapeClassTag code)
    same base (fun vertex => allowed vertex.val) (fun vertex => up vertex.val) ret key histogram
  rw [layer_focus_shape_label_multiplicity_numerator] at exactCount
  exact exactCount

end ReducibleFlow.Formal

