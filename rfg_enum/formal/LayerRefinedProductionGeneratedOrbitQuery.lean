module
public import LayerFocusShapeAdmissibleFamilies
public import LayerRefinedProductionAllocatedPortalQuery

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

theorem layer_refined_production_masked_query_inadmissible_zero [DecidableEq C]
    (cones : FiniteListing C) (forest : RootedFocusForest C) (allowed up : C → Bool)
    (physical : Nat) (returnPresent : Bool) (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses)
    (rejected : ¬ LayerFocusShapeAdmissible allowed up forest) :
    layerRefinedProductionMaskedRootQuery cones forest.val allowed up physical returnPresent key histogram = 0 := by
  rw [layer_refined_production_masked_query_spec]
  by_cases portals : ∀ vertex, ¬ allowed vertex = true → ∃ child, forest.val child = some vertex
  · rw [ite_eq_left portals]
    have exits : ¬ (fun vertex => forest.val vertex = none) = (fun vertex => up vertex = true) :=
      fun exits => rejected ⟨portals, exits⟩
    exact ite_eq_right exits
  · exact ite_eq_right portals

theorem layer_focus_shape_admissible_portal_sum (cones : FiniteListing C) (code : LayerFocusShapeCode)
    (allowed up : C → Bool) (weight : RootedFocusForest C → Int) :
    ((layerFocusShapeAdmissibleForestListing cones code allowed up).elements.map
      (fun forest => weight forest.val.val)).sum =
    ((portalTargetSetListing cones (fun vertex => up vertex = true) (fun vertex => ¬ allowed vertex = true)
      (layerFocusShapeInsideTargetCount code) (layerFocusShapeOutsideTargetCount code)).elements.map (fun targeted =>
        ((focusMarkedShapeListing cones (layerFocusShapeForest code)
          (portalTargetTag (fun vertex => up vertex = true) targeted.val)).elements.map
          (fun forest => weight forest.val)).sum)).sum := by
  let targets := portalTargetSetListing cones (fun vertex => up vertex = true) (fun vertex => ¬ allowed vertex = true)
    (layerFocusShapeInsideTargetCount code) (layerFocusShapeOutsideTargetCount code)
  let fibers := fun targeted : PortalTargetSet cones (fun vertex => up vertex = true) (fun vertex => ¬ allowed vertex = true)
      (layerFocusShapeInsideTargetCount code) (layerFocusShapeOutsideTargetCount code) =>
    focusMarkedShapeListing cones (layerFocusShapeForest code)
    (portalTargetTag (fun vertex => up vertex = true) targeted.val)
  let labels := layerFocusShapeAdmissiblePortalLabels cones code allowed up
  have reindexed := weighted_sum_relabel_integer (layerFocusShapeAdmissibleForestListing cones code allowed up)
    (sigmaListing targets fibers) labels (fun forest => weight forest.val.val)
    (fun coordinates => weight coordinates.snd.val) (fun _ => rfl)
  exact reindexed.trans (weighted_sigma_sum_integer targets fibers (fun coordinates => weight coordinates.snd.val))

/-- Every independent represented focus map contributes through the
native weighted portal evaluator, with the exact native per-code populations. -/
theorem layer_refined_production_represented_shape_portal_mass [DecidableEq C]
    (size : Nat) (code : LayerFocusShapeCode) (generated : code ∈ layerFocusShapeCodes size)
    (cones : FiniteListing C) (frees : FiniteListing F) (allowed up : C → Bool)
    (ret : Option F) (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    ((layerFocusShapeRepresentedForestListing cones code).elements.map (fun forest =>
      layerRefinedProductionMaskedRootQuery cones forest.val.val allowed up
        (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram)).sum =
      layerRefinedProductionAllocatedPortalMass code cones allowed up
        (layerFocusShapeInsideTargetCount code) (layerFocusShapeOutsideTargetCount code)
        (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram := by
  classical
  let weight := fun forest : RootedFocusForest C => layerRefinedProductionMaskedRootQuery cones forest.val allowed up
    (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram
  have restricted := weighted_subtype_sum_integer (layerFocusShapeRepresentedForestListing cones code)
    (fun forest => LayerFocusShapeAdmissible allowed up forest.val) (fun forest => weight forest.val)
  have sameWeight : ∀ forest : LayerFocusShapeRepresentedForest code C,
      (if LayerFocusShapeAdmissible allowed up forest.val then weight forest.val else 0) = weight forest.val := by
    intro forest
    by_cases accepted : LayerFocusShapeAdmissible allowed up forest.val
    · exact ite_eq_left accepted
    · exact (ite_eq_right accepted).trans
        (layer_refined_production_masked_query_inadmissible_zero cones forest.val allowed up
          (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram accepted).symm
  have unchanged := congrArg List.sum (List.map_congr_left
    (l := (layerFocusShapeRepresentedForestListing cones code).elements) (fun forest _ => sameWeight forest))
  exact unchanged.symm.trans (restricted.symm.trans
    ((layer_focus_shape_admissible_portal_sum cones code allowed up weight).trans
      (layer_refined_production_allocated_portal_mass size code generated cones frees allowed up
        (layerFocusShapeInsideTargetCount code) (layerFocusShapeOutsideTargetCount code) ret key histogram)))

/-- Complete optimized outer loop. It iterates the native rooted-shape
codes, constructs native compatible target/label representatives, computes
native automorphism/binomial weights and calls the genuine memo engine. -/
def layerRefinedProductionGeneratedOrbitQuery [DecidableEq C]
    (cones : FiniteListing C) (allowed up : C → Bool) (physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : Int :=
  ((layerFocusShapeCodes (cones.elements.length + 1)).map (fun code =>
    layerRefinedProductionAllocatedPortalMass code cones allowed up
      (layerFocusShapeInsideTargetCount code) (layerFocusShapeOutsideTargetCount code)
      physical returnPresent key histogram)).sum

/-- The actual executable generated-shape outer loop equals the entire
original labeled focus-family sum at every size, complete physical
histogram and query key, including every native failure branch. -/
theorem layer_refined_production_generated_orbit_query_all_focus [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (allowed up : C → Bool) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    ((forestListing cones).elements.map (fun forest => layerRefinedProductionMaskedRootQuery cones forest.val allowed up
      (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram)).sum =
      layerRefinedProductionGeneratedOrbitQuery cones allowed up
        (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram := by
  rw [layer_focus_shape_generated_forest_sum cones]
  apply congrArg List.sum
  apply List.map_congr_left
  intro code generated
  exact layer_refined_production_represented_shape_portal_mass (cones.elements.length + 1) code generated
    cones frees allowed up ret key histogram

/-- Complete native optimized refined evaluator versus the independent
literal level assembly specification. All generator, denominator,
allocation, recursion, pruning and memo bridges are used in this identity. -/
theorem layer_refined_production_generated_orbit_query_assembly [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (allowed up : C → Bool) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    layerRefinedProductionGeneratedOrbitQuery cones allowed up
      (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram =
    levelAssemblyExitMaskedTable cones frees (fun vertex => allowed vertex = true) ret (fun vertex => up vertex = true)
      (levelPhysicalRefinedDataWeight cones frees ret key (layerRefinedProductionClassHistogram histogram)) :=
  (layer_refined_production_generated_orbit_query_all_focus cones frees allowed up ret key histogram).symm.trans
    (layer_refined_production_masked_all_focus cones frees allowed up ret key histogram)

end ReducibleFlow.Formal

