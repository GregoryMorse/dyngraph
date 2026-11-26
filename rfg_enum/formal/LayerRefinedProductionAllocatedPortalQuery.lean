module
public import LayerFocusShapePortalFamilies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

theorem layer_refined_production_code_portal_target_sum [DecidableEq C]
    (size : Nat) (code : LayerFocusShapeCode) (generated : code ∈ layerFocusShapeCodes size)
    (cones : FiniteListing C) (frees : FiniteListing F) (allowed up : C → Bool) (inside outside : Nat)
    (portalChecked : nativePortalAllocationCheck cones allowed up inside outside = true)
    (classChecked : layerFocusShapeAllocationCheck code cones
      (nativePortalTargetTag cones allowed up inside outside) = true)
    (targeted : PortalTargetSet cones (fun vertex => up vertex = true)
      (fun vertex => ¬ allowed vertex = true) inside outside)
    (ret : Option F) (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    ((focusMarkedShapeListing cones (layerFocusShapeForest code)
      (portalTargetTag (fun vertex => up vertex = true) targeted.val)).elements.map (fun forest =>
        layerRefinedProductionMaskedRootQuery cones forest.val.val allowed up
          (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram)).sum =
      layerRefinedProductionAllocatedShapeMass code cones (nativePortalTargetTag cones allowed up inside outside)
        allowed up (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram := by
  let nativeTag := nativePortalTargetTag cones allowed up inside outside
  let same := (layer_focus_shape_allocation_check_iff code cones nativeTag).mp classChecked
  let base := nativePortalTargetSet cones allowed up inside outside portalChecked
  let nativeShape := layerFocusShapeAllocatedMarkedShape code cones nativeTag same
  let shape : FocusMarkedShapeFamily (layerFocusShapeForest code)
      (portalTargetTag (fun vertex => up vertex = true) base.val) :=
    ⟨nativeShape.val, nativeShape.property.1, fun vertex => (nativeShape.property.2 vertex).trans
      (native_portal_target_tag_semantic cones allowed up inside outside portalChecked vertex)⟩
  have targetSame : ∀ color, layerFocusShapeClassPopulation code color =
      (cones.elements.filter (fun vertex => decide
        (portalTargetTag (fun vertex => up vertex = true) targeted.val vertex = color))).length :=
    fun color => (same color).trans
      (layer_focus_shape_portal_bucket_sizes cones allowed up inside outside portalChecked targeted color).symm
  let value := layerRefinedProductionMaskedRootQuery cones nativeShape.val.val allowed up
    (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram
  have uniform := congrArg List.sum (List.map_congr_left
    (l := (focusMarkedShapeListing cones (layerFocusShapeForest code)
      (portalTargetTag (fun vertex => up vertex = true) targeted.val)).elements)
    (fun forest _ => layer_refined_production_code_portal_query_constant code cones frees allowed up inside outside
      targeted base forest shape ret key histogram))
  have constant := finite_listing_constant_integer
    (focusMarkedShapeListing cones (layerFocusShapeForest code)
      (portalTargetTag (fun vertex => up vertex = true) targeted.val)) value
  rw [cardinality_from_listing _, layer_focus_shape_allocated_marked_family_count size code generated cones _ targetSame]
    at constant
  unfold layerRefinedProductionAllocatedShapeMass
  rw [layer_focus_shape_checked_representative_some code cones _ classChecked]
  exact uniform.trans (constant.trans (Int.mul_comm _ _))

/-- Complete native per-shape portal mass: direct feasible target buckets,
native compatible labeling, native factorial/automorphism quotient, the
guarded two-binomial factor and one genuine masked memo evaluation. -/
def layerRefinedProductionAllocatedPortalMass [DecidableEq C]
    (code : LayerFocusShapeCode) (cones : FiniteListing C) (allowed up : C → Bool)
    (inside outside physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : Int :=
  if nativePortalAllocationCheck cones allowed up inside outside = true then
    (layerRefinedProductionPortalMultiplicity cones allowed up inside outside : Int) *
      layerRefinedProductionAllocatedShapeMass code cones (nativePortalTargetTag cones allowed up inside outside)
        allowed up physical returnPresent key histogram
  else 0

/-- All native guard branches equal the complete original portal-target
and marked-focus family sum, for every generated size and complete query.
Neither an unproved representative nor a finite-prefix count is used. -/
theorem layer_refined_production_allocated_portal_mass [DecidableEq C]
    (size : Nat) (code : LayerFocusShapeCode) (generated : code ∈ layerFocusShapeCodes size)
    (cones : FiniteListing C) (frees : FiniteListing F) (allowed up : C → Bool) (inside outside : Nat)
    (ret : Option F) (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    ((portalTargetSetListing cones (fun vertex => up vertex = true) (fun vertex => ¬ allowed vertex = true)
      inside outside).elements.map (fun targeted =>
        ((focusMarkedShapeListing cones (layerFocusShapeForest code)
          (portalTargetTag (fun vertex => up vertex = true) targeted.val)).elements.map (fun forest =>
            layerRefinedProductionMaskedRootQuery cones forest.val.val allowed up
              (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram)).sum)).sum =
      layerRefinedProductionAllocatedPortalMass code cones allowed up inside outside
        (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram := by
  by_cases portalChecked : nativePortalAllocationCheck cones allowed up inside outside = true
  · unfold layerRefinedProductionAllocatedPortalMass
    rw [ite_eq_left portalChecked]
    by_cases classChecked : layerFocusShapeAllocationCheck code cones
        (nativePortalTargetTag cones allowed up inside outside) = true
    · have uniform := congrArg List.sum (List.map_congr_left
        (l := (portalTargetSetListing cones (fun vertex => up vertex = true)
          (fun vertex => ¬ allowed vertex = true) inside outside).elements)
        (fun targeted _ => layer_refined_production_code_portal_target_sum size code generated cones frees allowed up
          inside outside portalChecked classChecked targeted ret key histogram))
      refine uniform.trans ((finite_listing_constant_integer _ _).trans ?_)
      rw [← layer_refined_production_portal_multiplicity_count]
      exact Int.mul_comm _ _
    · have each : ∀ targeted : PortalTargetSet cones (fun vertex => up vertex = true)
          (fun vertex => ¬ allowed vertex = true) inside outside,
          ((focusMarkedShapeListing cones (layerFocusShapeForest code)
            (portalTargetTag (fun vertex => up vertex = true) targeted.val)).elements.map (fun forest =>
              layerRefinedProductionMaskedRootQuery cones forest.val.val allowed up
                (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram)).sum = 0 := by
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
      have zero := congrArg List.sum (List.map_congr_left
        (l := (portalTargetSetListing cones (fun vertex => up vertex = true)
          (fun vertex => ¬ allowed vertex = true) inside outside).elements) (fun targeted _ => each targeted))
      unfold layerRefinedProductionAllocatedShapeMass
      rw [layer_focus_shape_checked_representative_none code cones _ classChecked]
      exact zero.trans ((finite_listing_constant_integer _ 0).trans (by simp))
  · have absent : ∀ targeted : PortalTargetSet cones (fun vertex => up vertex = true)
        (fun vertex => ¬ allowed vertex = true) inside outside, False :=
      fun targeted => portalChecked (native_portal_target_set_check cones allowed up inside outside targeted)
    have empty : (portalTargetSetListing cones (fun vertex => up vertex = true)
        (fun vertex => ¬ allowed vertex = true) inside outside).elements = [] :=
      List.eq_nil_iff_forall_not_mem.mpr (fun targeted _ => absent targeted)
    unfold layerRefinedProductionAllocatedPortalMass
    rw [ite_eq_right portalChecked, empty]
    rfl

end ReducibleFlow.Formal

