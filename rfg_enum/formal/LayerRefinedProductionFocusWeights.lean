module
public import LayerRefinedProductionFocusQuery
public import FixedMarkedSinkCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

/-- The displayed portal allocation factor, computed directly from the
labeled Boolean masks. Both forced-population underflow guards are retained. -/
def layerRefinedProductionPortalMultiplicity (cones : FiniteListing C)
    (allowed up : C → Bool) (inside outside : Nat) : Nat :=
  let upSize := (cones.elements.filter up).length
  let pX := (cones.elements.filter (fun c => up c && !allowed c)).length
  let pOther := (cones.elements.filter (fun c => !up c && !allowed c)).length
  (if pX ≤ inside then Binomial (upSize - pX) (inside - pX) else 0) *
    (if pOther ≤ outside then Binomial (cones.elements.length - upSize - pOther) (outside - pOther) else 0)

open Classical

theorem layer_refined_production_boolean_portal_population
    (cones : FiniteListing C) (allowed side : C → Bool) :
    selectionSize (subtypeListing cones (fun c => side c = true)).elements
      (fun c => ¬ allowed c.val = true) =
      (cones.elements.filter (fun c => side c && !allowed c)).length := by
  have counted := contained_selection_size cones
    (S := fun c => side c = true) (P := fun c => side c = true ∧ ¬ allowed c = true)
    (fun _ selected => selected.1)
  have restricted : subsetRestriction (fun c => side c = true)
      (fun c => side c = true ∧ ¬ allowed c = true) =
      (fun c : {c // side c = true} => ¬ allowed c.val = true) := by
    funext c
    exact propext ⟨fun selected => selected.2, fun selected => ⟨c.property, selected⟩⟩
  rw [restricted] at counted
  refine counted.trans (layer_plain_chosen_cone_count cones _ _ ?_)
  intro c
  simp

theorem layer_refined_production_portal_multiplicity_count
    (cones : FiniteListing C) (allowed up : C → Bool) (inside outside : Nat) :
    layerRefinedProductionPortalMultiplicity cones allowed up inside outside =
      finiteCardinality ⟨portalTargetSetListing cones (fun c => up c = true)
        (fun c => ¬ allowed c = true) inside outside⟩ := by
  rw [portal_target_set_count_by_sizes]
  have first := layer_refined_production_boolean_portal_population cones allowed up
  have complement : (fun c => ¬ up c = true) = (fun c => (!up c) = true) := by
    funext c
    simp
  have second := layer_refined_production_boolean_portal_population cones allowed (fun c => !up c)
  rw [complement, first, second,
    layer_plain_chosen_cone_count cones (fun c => up c = true) up (fun _ => Iff.rfl)]
  rfl

/-- One native masked memo query supplies the exact integer mass of all
labeled focus maps of this actual rooted shape and prescribed two-bit classes. -/
theorem layer_refined_production_marked_shape_query_factorial [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F)
    (shape : RootedFocusForest C) (tag : C → Bool × Bool)
    (same : ∀ i, (tagFiberListing cones (focusChartTag shape) i).elements.length =
      (tagFiberListing cones tag i).elements.length)
    (base : FocusMarkedShapeFamily shape tag) (allowed up : C → Bool) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    ((focusMarkedShapeListing cones shape tag).elements.map (fun forest =>
      layerRefinedProductionMaskedRootQuery cones forest.val.val allowed up
        (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram)).sum =
      (focusShapeLabelMultiplicity cones shape : Int) *
        layerRefinedProductionMaskedRootQuery cones base.val.val allowed up
          (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram := by
  have each : ∀ forest : FocusMarkedShapeFamily shape tag,
      layerRefinedProductionMaskedRootQuery cones forest.val.val allowed up
        (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram =
      layerRefinedProductionMaskedRootQuery cones base.val.val allowed up
        (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram := by
    intro forest
    apply layer_refined_production_focus_orbit_query_constant cones frees forest.val base.val _ allowed up ret key histogram
    apply Prod.ext
    · exact Quotient.sound ⟨focusMarkedShapeBetweenLabels shape tag forest base,
        focus_marked_shape_between_labels shape tag forest base⟩
    · exact funext (fun c => (forest.property.2 c).trans (base.property.2 c).symm)
  have uniform := congrArg List.sum (List.map_congr_left
    (l := (focusMarkedShapeListing cones shape tag).elements) (fun forest _ => each forest))
  refine uniform.trans ((finite_listing_constant_integer _ _).trans ?_)
  rw [cardinality_from_listing _ (focusMarkedShapeListing cones shape tag),
    focus_marked_shape_rooted_tree_formula cones cones shape tag same]
  exact Int.mul_comm _ _

theorem layer_refined_production_portal_representative_query [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (allowed up : C → Bool)
    (inside outside : Nat)
    (base : PortalTargetSet cones (fun c => up c = true) (fun c => ¬ allowed c = true) inside outside)
    (shape : RootedFocusForest C)
    (tags : ∀ c, focusChartTag shape c = portalTargetTag (fun c => up c = true) base.val c)
    (targeted : PortalTargetSet cones (fun c => up c = true) (fun c => ¬ allowed c = true) inside outside)
    (ret : Option F) (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    layerRefinedProductionMaskedRootQuery cones
      (portalFocusShapeRepresentative cones (fun c => up c = true) (fun c => allowed c = true)
        inside outside base shape tags targeted).val.val allowed up
      (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram =
    layerRefinedProductionMaskedRootQuery cones shape.val allowed up
      (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram := by
  let chart := equalColorSizeLabels cones cones (focusChartTag shape)
    (portalTargetTag (fun c => up c = true) targeted.val)
    (portal_focus_compatible_classes cones (fun c => up c = true) (fun c => allowed c = true)
      inside outside base shape tags targeted)
  let moved := portalFocusShapeRepresentative cones (fun c => up c = true) (fun c => allowed c = true)
    inside outside base shape tags targeted
  have image : transportForest chart.val shape = moved.val := rfl
  have firstPortals : ∀ c, ¬ allowed c = true → ∃ a, shape.val a = some c := fun c forbidden =>
    (focus_portal_tag_targeted shape _ base.val tags c).mpr (base.property.1 c forbidden)
  have secondPortals : ∀ c, ¬ allowed c = true → ∃ a, moved.val.val a = some c := fun c forbidden =>
    (focus_portal_tag_targeted moved.val _ targeted.val moved.property.2 c).mpr
      (targeted.property.1 c forbidden)
  have firstUp : (fun c => shape.val c = none) = (fun c => up c = true) :=
    funext (fun c => propext (focus_portal_tag_up shape _ base.val tags c))
  have secondUp : (fun c => moved.val.val c = none) = (fun c => up c = true) :=
    funext (fun c => propext (focus_portal_tag_up moved.val _ targeted.val moved.property.2 c))
  change layerRefinedProductionMaskedRootQuery cones moved.val.val allowed up _ _ _ _ = _
  rw [layer_refined_production_masked_query_spec, layer_refined_production_masked_query_spec,
    ite_eq_left firstPortals, ite_eq_left secondPortals, ite_eq_left firstUp, ite_eq_left secondUp]
  exact (layer_refined_production_encoded_query_relabel cones frees chart.val shape moved.val image
    (fun c => allowed c = true) ret firstPortals secondPortals key histogram).symm

/-- The portal targeted-set sum is replaced by its two guarded binomial
factors, the exact marked-shape factorial/automorphism quotient, and one
evaluation by the native pruned memo engine. The shape listings here are the
mathematical family being counted, not yet an executable shape enumerator. -/
theorem layer_refined_production_portal_shape_query_compression [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (allowed up : C → Bool)
    (inside outside : Nat)
    (base : PortalTargetSet cones (fun c => up c = true) (fun c => ¬ allowed c = true) inside outside)
    (shape : RootedFocusForest C)
    (tags : ∀ c, focusChartTag shape c = portalTargetTag (fun c => up c = true) base.val c)
    (ret : Option F) (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    ((portalTargetSetListing cones (fun c => up c = true) (fun c => ¬ allowed c = true) inside outside).elements.map
      (fun targeted => ((focusMarkedShapeListing cones shape
        (portalTargetTag (fun c => up c = true) targeted.val)).elements.map (fun forest =>
          layerRefinedProductionMaskedRootQuery cones forest.val.val allowed up
            (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram)).sum)).sum =
      (layerRefinedProductionPortalMultiplicity cones allowed up inside outside : Int) *
        (focusShapeLabelMultiplicity cones shape : Int) *
          layerRefinedProductionMaskedRootQuery cones shape.val allowed up
            (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram := by
  have each : ∀ targeted : PortalTargetSet cones (fun c => up c = true)
      (fun c => ¬ allowed c = true) inside outside,
      ((focusMarkedShapeListing cones shape (portalTargetTag (fun c => up c = true) targeted.val)).elements.map
        (fun forest => layerRefinedProductionMaskedRootQuery cones forest.val.val allowed up
          (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram)).sum =
      (focusShapeLabelMultiplicity cones shape : Int) *
        layerRefinedProductionMaskedRootQuery cones shape.val allowed up
          (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram := by
    intro targeted
    rw [layer_refined_production_marked_shape_query_factorial cones frees shape
      (portalTargetTag (fun c => up c = true) targeted.val)
      (portal_focus_compatible_classes cones (fun c => up c = true) (fun c => allowed c = true)
        inside outside base shape tags targeted)
      (portalFocusShapeRepresentative cones (fun c => up c = true) (fun c => allowed c = true)
        inside outside base shape tags targeted) allowed up ret key histogram,
      layer_refined_production_portal_representative_query cones frees allowed up inside outside base shape tags
        targeted ret key histogram]
  have uniform := congrArg List.sum (List.map_congr_left
    (l := (portalTargetSetListing cones (fun c => up c = true)
      (fun c => ¬ allowed c = true) inside outside).elements) (fun targeted _ => each targeted))
  refine uniform.trans ((finite_listing_constant_integer _ _).trans ?_)
  rw [← layer_refined_production_portal_multiplicity_count]
  rw [Int.mul_comm, Int.mul_assoc]

end ReducibleFlow.Formal

