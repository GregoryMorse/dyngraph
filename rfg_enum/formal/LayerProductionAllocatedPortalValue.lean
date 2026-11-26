module
public import LayerFocusShapePortalFamilies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- Native portal allocation and shape multiplicity applied to a full
focus observation. The runtime representative is built by bucket ranks. -/
def layerProductionAllocatedPortalValue [DecidableEq C] (code : LayerFocusShapeCode)
    (cones : FiniteListing C) (allowed up : C → Bool) (inside outside : Nat)
    (value : RootedFocusForest C → Int) : Int :=
  if nativePortalAllocationCheck cones allowed up inside outside = true then
    match layerFocusShapeCheckedRepresentative code cones (nativePortalTargetTag cones allowed up inside outside) with
    | none => 0
    | some representative => (layerRefinedProductionPortalMultiplicity cones allowed up inside outside : Int) *
        ((layerFocusShapeNativeLabelMultiplicity code : Int) * value representative.val)
  else 0

/-- Uniformity is the sole observation-specific premise. Shape counts,
native allocation and every rejected branch are proved from the actual
families and all-size generated-code classification. -/
theorem layer_production_allocated_portal_value [DecidableEq C] (size : Nat)
    (code : LayerFocusShapeCode) (generated : code ∈ layerFocusShapeCodes size)
    (cones : FiniteListing C) (allowed up : C → Bool) (inside outside : Nat)
    (value : RootedFocusForest C → Int)
    (uniform : ∀ (firstTarget secondTarget : PortalTargetSet cones (fun vertex => up vertex = true)
        (fun vertex => ¬ allowed vertex = true) inside outside)
      (first : FocusMarkedShapeFamily (layerFocusShapeForest code)
        (portalTargetTag (fun vertex => up vertex = true) firstTarget.val))
      (second : FocusMarkedShapeFamily (layerFocusShapeForest code)
        (portalTargetTag (fun vertex => up vertex = true) secondTarget.val)), value first.val = value second.val) :
    ((portalTargetSetListing cones (fun vertex => up vertex = true) (fun vertex => ¬ allowed vertex = true)
      inside outside).elements.map (fun targeted =>
        ((focusMarkedShapeListing cones (layerFocusShapeForest code)
          (portalTargetTag (fun vertex => up vertex = true) targeted.val)).elements.map
          (fun forest => value forest.val)).sum)).sum =
      layerProductionAllocatedPortalValue code cones allowed up inside outside value := by
  by_cases portalChecked : nativePortalAllocationCheck cones allowed up inside outside = true
  · unfold layerProductionAllocatedPortalValue
    rw [ite_eq_left portalChecked]
    by_cases classChecked : layerFocusShapeAllocationCheck code cones
        (nativePortalTargetTag cones allowed up inside outside) = true
    · let nativeTag := nativePortalTargetTag cones allowed up inside outside
      let same := (layer_focus_shape_allocation_check_iff code cones nativeTag).mp classChecked
      let base := nativePortalTargetSet cones allowed up inside outside portalChecked
      let nativeShape := layerFocusShapeAllocatedMarkedShape code cones nativeTag same
      let shape : FocusMarkedShapeFamily (layerFocusShapeForest code)
          (portalTargetTag (fun vertex => up vertex = true) base.val) :=
        ⟨nativeShape.val, nativeShape.property.1, fun vertex => (nativeShape.property.2 vertex).trans
          (native_portal_target_tag_semantic cones allowed up inside outside portalChecked vertex)⟩
      have each : ∀ targeted : PortalTargetSet cones (fun vertex => up vertex = true)
          (fun vertex => ¬ allowed vertex = true) inside outside,
          ((focusMarkedShapeListing cones (layerFocusShapeForest code)
            (portalTargetTag (fun vertex => up vertex = true) targeted.val)).elements.map
            (fun forest => value forest.val)).sum =
          (layerFocusShapeNativeLabelMultiplicity code : Int) * value nativeShape.val := by
        intro targeted
        have targetSame : ∀ color, layerFocusShapeClassPopulation code color =
            (cones.elements.filter (fun vertex => decide
              (portalTargetTag (fun vertex => up vertex = true) targeted.val vertex = color))).length :=
          fun color => (same color).trans
            (layer_focus_shape_portal_bucket_sizes cones allowed up inside outside portalChecked targeted color).symm
        have constant := finite_listing_constant_integer
          (focusMarkedShapeListing cones (layerFocusShapeForest code)
            (portalTargetTag (fun vertex => up vertex = true) targeted.val)) (value nativeShape.val)
        rw [cardinality_from_listing _, layer_focus_shape_allocated_marked_family_count size code generated cones _ targetSame]
          at constant
        exact (congrArg List.sum (List.map_congr_left
          (l := (focusMarkedShapeListing cones (layerFocusShapeForest code)
            (portalTargetTag (fun vertex => up vertex = true) targeted.val)).elements)
          (fun forest _ => uniform targeted base forest shape))).trans (constant.trans (Int.mul_comm _ _))
      rw [layer_focus_shape_checked_representative_some code cones _ classChecked]
      have grouped := congrArg List.sum (List.map_congr_left
        (l := (portalTargetSetListing cones (fun vertex => up vertex = true)
          (fun vertex => ¬ allowed vertex = true) inside outside).elements) (fun targeted _ => each targeted))
      refine grouped.trans ((finite_listing_constant_integer _ _).trans ?_)
      rw [← layer_refined_production_portal_multiplicity_count]
      exact Int.mul_comm _ _
    · rw [layer_focus_shape_checked_representative_none code cones _ classChecked]
      have each : ∀ targeted : PortalTargetSet cones (fun vertex => up vertex = true)
          (fun vertex => ¬ allowed vertex = true) inside outside,
          ((focusMarkedShapeListing cones (layerFocusShapeForest code)
            (portalTargetTag (fun vertex => up vertex = true) targeted.val)).elements.map
            (fun forest => value forest.val)).sum = 0 := by
        intro targeted
        have absent : ∀ forest : FocusMarkedShapeFamily (layerFocusShapeForest code)
            (portalTargetTag (fun vertex => up vertex = true) targeted.val), False :=
          fun forest => classChecked
            (layer_focus_shape_portal_family_check code cones allowed up inside outside portalChecked targeted forest)
        have empty : (focusMarkedShapeListing cones (layerFocusShapeForest code)
            (portalTargetTag (fun vertex => up vertex = true) targeted.val)).elements = [] :=
          List.eq_nil_iff_forall_not_mem.mpr (fun forest _ => absent forest)
        rw [empty]
        rfl
      exact (congrArg List.sum (List.map_congr_left
        (l := (portalTargetSetListing cones (fun vertex => up vertex = true)
          (fun vertex => ¬ allowed vertex = true) inside outside).elements) (fun targeted _ => each targeted))).trans
        (sum_map_zero_integer _)
  · have absent : ∀ targeted : PortalTargetSet cones (fun vertex => up vertex = true)
        (fun vertex => ¬ allowed vertex = true) inside outside, False :=
      fun targeted => portalChecked (native_portal_target_set_check cones allowed up inside outside targeted)
    have empty : (portalTargetSetListing cones (fun vertex => up vertex = true)
        (fun vertex => ¬ allowed vertex = true) inside outside).elements = [] :=
      List.eq_nil_iff_forall_not_mem.mpr (fun targeted _ => absent targeted)
    unfold layerProductionAllocatedPortalValue
    rw [ite_eq_right portalChecked, empty]
    rfl

end ReducibleFlow.Formal

