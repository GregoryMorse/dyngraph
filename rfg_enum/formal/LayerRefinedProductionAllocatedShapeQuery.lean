module
public import LayerFocusShapeLabelAllocation
public import LayerFocusShapeAutomorphismWeight

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

theorem layer_focus_shape_marked_family_same_orbit (code : LayerFocusShapeCode)
    (targetTag : C → Bool × Bool)
    (first second : FocusMarkedShapeFamily (layerFocusShapeForest code) targetTag) :
    focusOrbitTag first.val = focusOrbitTag second.val := by
  apply Prod.ext
  · obtain ⟨firstLabels, firstCarried⟩ := first.property.1
    obtain ⟨secondLabels, secondCarried⟩ := second.property.1
    apply Quotient.sound
    refine ⟨firstLabels.symm.trans secondLabels, ?_⟩
    rw [transport_forest_composition, ← firstCarried, transport_forest_roundtrip, secondCarried]
  · exact funext (fun vertex => (first.property.2 vertex).trans (second.property.2 vertex).symm)

theorem layer_focus_shape_allocated_marked_family_count [DecidableEq C]
    (size : Nat) (code : LayerFocusShapeCode) (generated : code ∈ layerFocusShapeCodes size)
    (cones : FiniteListing C) (targetTag : C → Bool × Bool)
    (same : ∀ color, layerFocusShapeClassPopulation code color =
      (cones.elements.filter (fun vertex => decide (targetTag vertex = color))).length) :
    (focusMarkedShapeListing cones (layerFocusShapeForest code) targetTag).elements.length =
      layerFocusShapeNativeLabelMultiplicity code := by
  let nativeChart := layerFocusShapeLabelAllocation code cones targetTag same
  let chart : ColoredLabelIso (focusChartTag (layerFocusShapeForest code)) targetTag :=
    ⟨nativeChart.val, fun vertex => (nativeChart.property vertex).trans (layer_focus_shape_class_tag code vertex)⟩
  have counted := focus_marked_shape_factorial_formula (layerFocusShapeVertexListing code) cones
    (layerFocusShapeForest code) targetTag chart
  rw [focus_grafted_automorphism_count, ← layer_focus_shape_factorial_numerator,
    ← layer_focus_shape_native_grafted_automorphism_count size code generated] at counted
  exact counted

theorem layer_refined_production_allocated_shape_query_constant [DecidableEq C]
    (code : LayerFocusShapeCode) (cones : FiniteListing C) (frees : FiniteListing F)
    (targetTag : C → Bool × Bool)
    (same : ∀ color, layerFocusShapeClassPopulation code color =
      (cones.elements.filter (fun vertex => decide (targetTag vertex = color))).length)
    (forest : FocusMarkedShapeFamily (layerFocusShapeForest code) targetTag)
    (allowed up : C → Bool) (ret : Option F) (key : Nat × Nat × Bool)
    (histogram : LayerRefinedProductionClasses) :
    layerRefinedProductionMaskedRootQuery cones forest.val.val allowed up
      (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram =
    layerRefinedProductionMaskedRootQuery cones (layerFocusShapeAllocatedForest code cones targetTag same).val
      allowed up (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram :=
  layer_refined_production_focus_orbit_query_constant cones frees forest.val
    (layerFocusShapeAllocatedForest code cones targetTag same)
    (layer_focus_shape_marked_family_same_orbit code targetTag forest
      (layerFocusShapeAllocatedMarkedShape code cones targetTag same)) allowed up ret key histogram

/-- A complete native checked representative and exact native quotient
call the genuine masked memo evaluator on the actual labeled cone carrier. -/
def layerRefinedProductionAllocatedShapeMass [DecidableEq C]
    (code : LayerFocusShapeCode) (cones : FiniteListing C) (targetTag : C → Bool × Bool)
    (allowed up : C → Bool) (physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : Int :=
  match layerFocusShapeCheckedRepresentative code cones targetTag with
  | none => 0
  | some representative => (layerFocusShapeNativeLabelMultiplicity code : Int) *
      layerRefinedProductionMaskedRootQuery cones representative.val.val allowed up physical returnPresent key histogram

/-- Both runtime branches are exact: a successful allocation gives the
complete literal marked-family sum; a rejected class check has no such
forests and contributes zero. No representative oracle is assumed. -/
theorem layer_refined_production_allocated_shape_mass [DecidableEq C]
    (size : Nat) (code : LayerFocusShapeCode) (generated : code ∈ layerFocusShapeCodes size)
    (cones : FiniteListing C) (frees : FiniteListing F) (targetTag : C → Bool × Bool)
    (allowed up : C → Bool) (ret : Option F) (key : Nat × Nat × Bool)
    (histogram : LayerRefinedProductionClasses) :
    ((focusMarkedShapeListing cones (layerFocusShapeForest code) targetTag).elements.map (fun forest =>
      layerRefinedProductionMaskedRootQuery cones forest.val.val allowed up
        (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram)).sum =
      layerRefinedProductionAllocatedShapeMass code cones targetTag allowed up
        (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram := by
  by_cases checked : layerFocusShapeAllocationCheck code cones targetTag = true
  · let same := (layer_focus_shape_allocation_check_iff code cones targetTag).mp checked
    let value := layerRefinedProductionMaskedRootQuery cones
      (layerFocusShapeAllocatedForest code cones targetTag same).val allowed up
      (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram
    have uniform := congrArg List.sum (List.map_congr_left
      (l := (focusMarkedShapeListing cones (layerFocusShapeForest code) targetTag).elements)
      (fun forest _ => layer_refined_production_allocated_shape_query_constant code cones frees targetTag same forest
        allowed up ret key histogram))
    have constant := finite_listing_constant_integer
      (focusMarkedShapeListing cones (layerFocusShapeForest code) targetTag) value
    rw [cardinality_from_listing _, layer_focus_shape_allocated_marked_family_count size code generated cones targetTag same]
      at constant
    unfold layerRefinedProductionAllocatedShapeMass
    rw [layer_focus_shape_checked_representative_some code cones targetTag checked]
    exact uniform.trans (constant.trans (Int.mul_comm _ _))
  · have absent : ∀ forest : FocusMarkedShapeFamily (layerFocusShapeForest code) targetTag, False :=
      fun forest => checked (layer_focus_shape_marked_family_allocation_check code cones targetTag forest)
    have empty : (focusMarkedShapeListing cones (layerFocusShapeForest code) targetTag).elements = [] :=
      List.eq_nil_iff_forall_not_mem.mpr (fun forest _ => absent forest)
    unfold layerRefinedProductionAllocatedShapeMass
    rw [layer_focus_shape_checked_representative_none code cones targetTag checked, empty]
    rfl

end ReducibleFlow.Formal

