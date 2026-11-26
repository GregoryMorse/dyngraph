module
public import LayerFocusShapeAutomorphismWeight
public import LayerRefinedProductionShapeQuery

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

variable {F : Type}

/-- Fully native marked-shape weight multiplying one genuine memo query. -/
def layerRefinedProductionShapeMarkedMass (code : LayerFocusShapeCode)
    (allowed up : List Nat → Bool) (physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : Int :=
  (layerFocusShapeNativeLabelMultiplicity code : Int) *
    layerRefinedProductionShapeMaskedQuery code allowed up physical returnPresent key histogram

theorem layer_refined_production_native_shape_marked_query (size : Nat) (code : LayerFocusShapeCode)
    (generated : code ∈ layerFocusShapeCodes size)
    (frees : FiniteListing F) (allowed up : List Nat → Bool) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    ((focusMarkedShapeListing (layerFocusShapeVertexListing code)
      (layerFocusShapeForest code) (layerFocusShapeClassTag code)).elements.map (fun forest =>
        layerRefinedProductionMaskedRootQuery (layerFocusShapeVertexListing code) forest.val.val
          (fun vertex => allowed vertex.val) (fun vertex => up vertex.val)
          (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram)).sum =
      layerRefinedProductionShapeMarkedMass code allowed up
        (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram := by
  rw [layer_refined_production_shape_marked_query]
  unfold layerRefinedProductionShapeMarkedMass layerFocusShapeNativeLabelMultiplicity
  rw [layer_focus_shape_native_grafted_automorphism_count size code generated]

/-- The guarded native two-binomial portal factor and native exact
factorial/automorphism quotient both multiply the same actual memo query. -/
def layerRefinedProductionShapePortalMass (code : LayerFocusShapeCode)
    (allowed up : List Nat → Bool) (inside outside physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : Int :=
  (layerRefinedProductionPortalMultiplicity (layerFocusShapeVertexListing code)
    (fun vertex => allowed vertex.val) (fun vertex => up vertex.val) inside outside : Int) *
      layerRefinedProductionShapeMarkedMass code allowed up physical returnPresent key histogram

theorem layer_refined_production_native_shape_portal_query (size : Nat) (code : LayerFocusShapeCode)
    (generated : code ∈ layerFocusShapeCodes size)
    (frees : FiniteListing F) (allowed up : List Nat → Bool) (inside outside : Nat)
    (base : PortalTargetSet (layerFocusShapeVertexListing code)
      (fun vertex => up vertex.val = true) (fun vertex => ¬ allowed vertex.val = true) inside outside)
    (tags : ∀ vertex, focusChartTag (layerFocusShapeForest code) vertex =
      portalTargetTag (fun vertex => up vertex.val = true) base.val vertex)
    (ret : Option F) (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    ((portalTargetSetListing (layerFocusShapeVertexListing code)
      (fun vertex => up vertex.val = true) (fun vertex => ¬ allowed vertex.val = true) inside outside).elements.map
      (fun targeted => ((focusMarkedShapeListing (layerFocusShapeVertexListing code) (layerFocusShapeForest code)
        (portalTargetTag (fun vertex => up vertex.val = true) targeted.val)).elements.map (fun forest =>
          layerRefinedProductionMaskedRootQuery (layerFocusShapeVertexListing code) forest.val.val
            (fun vertex => allowed vertex.val) (fun vertex => up vertex.val)
            (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram)).sum)).sum =
      layerRefinedProductionShapePortalMass code allowed up inside outside
        (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram := by
  rw [layer_refined_production_portal_shape_query_compression (layerFocusShapeVertexListing code) frees
    (fun vertex => allowed vertex.val) (fun vertex => up vertex.val) inside outside base
    (layerFocusShapeForest code) tags ret key histogram]
  rw [← layer_focus_shape_native_label_multiplicity size code generated]
  exact Int.mul_assoc _ _ _

end ReducibleFlow.Formal

