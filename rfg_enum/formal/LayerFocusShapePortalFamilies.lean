module
public import NativePortalAllocation
public import LayerRefinedProductionAllocatedShapeQuery

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

/-- Every literal portal set has the same four bucket lengths as the
direct native forced/optional representative. -/
theorem layer_focus_shape_portal_bucket_sizes [DecidableEq C]
    (cones : FiniteListing C) (allowed up : C → Bool) (inside outside : Nat)
    (checked : nativePortalAllocationCheck cones allowed up inside outside = true)
    (targeted : PortalTargetSet cones (fun vertex => up vertex = true)
      (fun vertex => ¬ allowed vertex = true) inside outside) (color : Bool × Bool) :
    (cones.elements.filter (fun vertex => decide
      (portalTargetTag (fun vertex => up vertex = true) targeted.val vertex = color))).length =
    (cones.elements.filter (fun vertex => decide
      (nativePortalTargetTag cones allowed up inside outside vertex = color))).length := by
  let base := nativePortalTargetSet cones allowed up inside outside checked
  have nativeTags := funext (native_portal_target_tag_semantic cones allowed up inside outside checked)
  have nativeFibers := congrArg (fun tag : C → Bool × Bool => (tagFiberListing cones tag color).elements.length) nativeTags
  exact (native_tag_fiber_semantic_length cones (portalTargetTag (fun vertex => up vertex = true) targeted.val) color).trans
    ((portal_target_color_sizes_equal cones (fun vertex => up vertex = true) (fun vertex => ¬ allowed vertex = true)
      inside outside targeted base color).trans
      (nativeFibers.symm.trans
        (native_tag_fiber_semantic_length cones (nativePortalTargetTag cones allowed up inside outside) color).symm))

theorem layer_focus_shape_portal_family_check [DecidableEq C] (code : LayerFocusShapeCode)
    (cones : FiniteListing C) (allowed up : C → Bool) (inside outside : Nat)
    (checked : nativePortalAllocationCheck cones allowed up inside outside = true)
    (targeted : PortalTargetSet cones (fun vertex => up vertex = true)
      (fun vertex => ¬ allowed vertex = true) inside outside)
    (forest : FocusMarkedShapeFamily (layerFocusShapeForest code)
      (portalTargetTag (fun vertex => up vertex = true) targeted.val)) :
    layerFocusShapeAllocationCheck code cones (nativePortalTargetTag cones allowed up inside outside) = true := by
  have actual := (layer_focus_shape_allocation_check_iff code cones _).mp
    (layer_focus_shape_marked_family_allocation_check code cones _ forest)
  apply (layer_focus_shape_allocation_check_iff code cones _).mpr
  intro color
  exact (actual color).trans (layer_focus_shape_portal_bucket_sizes cones allowed up inside outside checked targeted color)

/-- Literal focus maps represented by the same generated code, under
different admissible portal-target sets, give the same genuine memo query.
The actual label transport and both portal/UP guards are derived here. -/
theorem layer_refined_production_code_portal_query_constant [DecidableEq C]
    (code : LayerFocusShapeCode) (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed up : C → Bool) (inside outside : Nat)
    (firstTarget secondTarget : PortalTargetSet cones (fun vertex => up vertex = true)
      (fun vertex => ¬ allowed vertex = true) inside outside)
    (first : FocusMarkedShapeFamily (layerFocusShapeForest code)
      (portalTargetTag (fun vertex => up vertex = true) firstTarget.val))
    (second : FocusMarkedShapeFamily (layerFocusShapeForest code)
      (portalTargetTag (fun vertex => up vertex = true) secondTarget.val))
    (ret : Option F) (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    layerRefinedProductionMaskedRootQuery cones first.val.val allowed up
      (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram =
    layerRefinedProductionMaskedRootQuery cones second.val.val allowed up
      (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram := by
  obtain ⟨firstLabels, firstCarried⟩ := first.property.1
  obtain ⟨secondLabels, secondCarried⟩ := second.property.1
  let labels := firstLabels.symm.trans secondLabels
  have carried : transportForest labels first.val = second.val := by
    rw [transport_forest_composition, ← firstCarried, transport_forest_roundtrip, secondCarried]
  have firstPortals : ∀ vertex, ¬ allowed vertex = true → ∃ child, first.val.val child = some vertex :=
    fun vertex forbidden => (focus_portal_tag_targeted first.val _ firstTarget.val first.property.2 vertex).mpr
      (firstTarget.property.1 vertex forbidden)
  have secondPortals : ∀ vertex, ¬ allowed vertex = true → ∃ child, second.val.val child = some vertex :=
    fun vertex forbidden => (focus_portal_tag_targeted second.val _ secondTarget.val second.property.2 vertex).mpr
      (secondTarget.property.1 vertex forbidden)
  have firstUp : (fun vertex => first.val.val vertex = none) = (fun vertex => up vertex = true) :=
    funext (fun vertex => propext (focus_portal_tag_up first.val _ firstTarget.val first.property.2 vertex))
  have secondUp : (fun vertex => second.val.val vertex = none) = (fun vertex => up vertex = true) :=
    funext (fun vertex => propext (focus_portal_tag_up second.val _ secondTarget.val second.property.2 vertex))
  rw [layer_refined_production_masked_query_spec, layer_refined_production_masked_query_spec,
    ite_eq_left firstPortals, ite_eq_left secondPortals, ite_eq_left firstUp, ite_eq_left secondUp]
  exact layer_refined_production_encoded_query_relabel cones frees labels first.val second.val carried
    (fun vertex => allowed vertex = true) ret firstPortals secondPortals key histogram

end ReducibleFlow.Formal

