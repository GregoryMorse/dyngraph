module
public import AdmissibleFocusAssemblyRelabeling
public import PortalTargetColorSizes

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem focus_portal_tag_up (forest : RootedFocusForest C) (up targeted : C → Prop)
    (tags : ∀ c, focusChartTag forest c = portalTargetTag up targeted c) (c : C) : FocusIsUp forest c ↔ up c := by
  have bits := congrArg Prod.fst (tags c)
  by_cases old : FocusIsUp forest c <;> by_cases new : up c <;> simp_all [focusChartTag, portalTargetTag]

theorem focus_portal_tag_targeted (forest : RootedFocusForest C) (up targeted : C → Prop)
    (tags : ∀ c, focusChartTag forest c = portalTargetTag up targeted c) (c : C) : FocusHasChild forest c ↔ targeted c := by
  have bits := congrArg Prod.snd (tags c)
  by_cases old : FocusHasChild forest c <;> by_cases new : targeted c <;> simp_all [focusChartTag, portalTargetTag]

noncomputable def focusShapeLabelMultiplicity (cones : FiniteListing C) (shape : RootedFocusForest C) : Nat :=
  (focusChartClassListing.elements.map (fun i => Factorial
    (tagFiberListing cones (focusChartTag shape) i).elements.length)).prod /
      (graftedTreeAutomorphismListing cones shape).elements.length

theorem portal_focus_compatible_classes (cones : FiniteListing C) (up allowed : C → Prop)
    (inside outside : Nat) (base : PortalTargetSet cones up (fun c => ¬ allowed c) inside outside)
    (shape : RootedFocusForest C) (tags : ∀ c, focusChartTag shape c = portalTargetTag up base.val c)
    (targeted : PortalTargetSet cones up (fun c => ¬ allowed c) inside outside) (i : Bool × Bool) :
    (tagFiberListing cones (focusChartTag shape) i).elements.length =
      (tagFiberListing cones (portalTargetTag up targeted.val) i).elements.length := by
  rw [funext tags]
  exact portal_target_color_sizes_equal cones up (fun c => ¬ allowed c) inside outside base targeted i

noncomputable def portalFocusShapeRepresentative (cones : FiniteListing C) (up allowed : C → Prop)
    (inside outside : Nat) (base : PortalTargetSet cones up (fun c => ¬ allowed c) inside outside)
    (shape : RootedFocusForest C) (tags : ∀ c, focusChartTag shape c = portalTargetTag up base.val c)
    (targeted : PortalTargetSet cones up (fun c => ¬ allowed c) inside outside) :
    FocusMarkedShapeFamily shape (portalTargetTag up targeted.val) :=
  focusChartMarkedShape shape (portalTargetTag up targeted.val)
    (equalColorSizeLabels cones cones (focusChartTag shape) (portalTargetTag up targeted.val)
      (portal_focus_compatible_classes cones up allowed inside outside base shape tags targeted))

theorem portal_focus_representative_level_mass (cones : FiniteListing C) (frees : FiniteListing F)
    (up allowed : C → Prop) (inside outside : Nat)
    (base : PortalTargetSet cones up (fun c => ¬ allowed c) inside outside)
    (shape : RootedFocusForest C) (tags : ∀ c, focusChartTag shape c = portalTargetTag up base.val c)
    (targeted : PortalTargetSet cones up (fun c => ¬ allowed c) inside outside)
    (ret : Option F) (weight : LevelAssemblyOrbitKey C → Nat) :
    fixedFocusLevelKeyMass cones frees
      (portalFocusShapeRepresentative cones up allowed inside outside base shape tags targeted).val allowed ret weight =
        fixedFocusLevelKeyMass cones frees shape allowed ret weight := by
  let chart := equalColorSizeLabels cones cones (focusChartTag shape) (portalTargetTag up targeted.val)
    (portal_focus_compatible_classes cones up allowed inside outside base shape tags targeted)
  let moved := portalFocusShapeRepresentative cones up allowed inside outside base shape tags targeted
  have image : transportForest chart.val shape = moved.val := rfl
  have firstPortals : ∀ c, ¬ allowed c → FocusHasChild shape c := fun c forbidden =>
    (focus_portal_tag_targeted shape up base.val tags c).mpr (base.property.1 c forbidden)
  have secondPortals : ∀ c, ¬ allowed c → FocusHasChild moved.val c := fun c forbidden =>
    (focus_portal_tag_targeted moved.val up targeted.val moved.property.2 c).mpr (targeted.property.1 c forbidden)
  exact (admissible_focus_level_mass_relabel cones frees chart.val shape moved.val image allowed ret
    firstPortals secondPortals (fun c => (focus_portal_tag_up shape up base.val tags c).trans
      (focus_portal_tag_up moved.val up targeted.val moved.property.2 c).symm) weight).symm

/-- The complete portal-filtered shape sum: the same rooted-shape
assembly mass is used for every compatible targeted set, with the
actual forced-subset count supplying its multiplicity. -/
theorem portal_filtered_focus_weighted_count (cones : FiniteListing C) (frees : FiniteListing F)
    (up allowed : C → Prop) (inside outside : Nat)
    (base : PortalTargetSet cones up (fun c => ¬ allowed c) inside outside)
    (shape : RootedFocusForest C) (tags : ∀ c, focusChartTag shape c = portalTargetTag up base.val c)
    (ret : Option F) (weight : LevelAssemblyOrbitKey C → Nat) :
    ((portalTargetSetListing cones up (fun c => ¬ allowed c) inside outside).elements.map (fun targeted =>
      ((focusMarkedShapeListing cones shape (portalTargetTag up targeted.val)).elements.map (fun forest =>
        fixedFocusLevelKeyMass cones frees forest.val allowed ret weight)).sum)).sum =
      finiteCardinality ⟨portalTargetSetListing cones up (fun c => ¬ allowed c) inside outside⟩ *
        focusShapeLabelMultiplicity cones shape * fixedFocusLevelKeyMass cones frees shape allowed ret weight := by
  have each : ∀ targeted : PortalTargetSet cones up (fun c => ¬ allowed c) inside outside,
      ((focusMarkedShapeListing cones shape (portalTargetTag up targeted.val)).elements.map (fun forest =>
        fixedFocusLevelKeyMass cones frees forest.val allowed ret weight)).sum =
        focusShapeLabelMultiplicity cones shape * fixedFocusLevelKeyMass cones frees shape allowed ret weight := by
    intro targeted
    rw [focus_marked_shape_level_weighted_factorial_formula cones frees shape (portalTargetTag up targeted.val)
      (portal_focus_compatible_classes cones up allowed inside outside base shape tags targeted)
      (portalFocusShapeRepresentative cones up allowed inside outside base shape tags targeted) allowed ret weight,
      portal_focus_representative_level_mass cones frees up allowed inside outside base shape tags targeted ret weight]
    rfl
  have uniform := congrArg List.sum (List.map_congr_left
    (l := (portalTargetSetListing cones up (fun c => ¬ allowed c) inside outside).elements)
    (fun targeted _ => each targeted))
  refine uniform.trans ((sum_map_constant _ _).trans ?_)
  rw [cardinality_from_listing _ (portalTargetSetListing cones up (fun c => ¬ allowed c) inside outside), Nat.mul_assoc]

theorem portal_filtered_focus_two_binomial_compression (cones : FiniteListing C) (frees : FiniteListing F)
    (up allowed : C → Prop) (inside outside : Nat)
    (base : PortalTargetSet cones up (fun c => ¬ allowed c) inside outside)
    (shape : RootedFocusForest C) (tags : ∀ c, focusChartTag shape c = portalTargetTag up base.val c)
    (ret : Option F) (weight : LevelAssemblyOrbitKey C → Nat) :
    let pX := selectionSize (subtypeListing cones up).elements (fun c => ¬ allowed c.val)
    let pOther := selectionSize (subtypeListing cones (fun c => ¬ up c)).elements (fun c => ¬ allowed c.val)
    ((portalTargetSetListing cones up (fun c => ¬ allowed c) inside outside).elements.map (fun targeted =>
      ((focusMarkedShapeListing cones shape (portalTargetTag up targeted.val)).elements.map (fun forest =>
        fixedFocusLevelKeyMass cones frees forest.val allowed ret weight)).sum)).sum =
      ((if pX ≤ inside then Binomial (selectionSize cones.elements up - pX) (inside - pX) else 0) *
        (if pOther ≤ outside then Binomial (cones.elements.length - selectionSize cones.elements up - pOther)
          (outside - pOther) else 0)) *
        focusShapeLabelMultiplicity cones shape * fixedFocusLevelKeyMass cones frees shape allowed ret weight := by
  dsimp only
  rw [portal_filtered_focus_weighted_count cones frees up allowed inside outside base shape tags ret weight,
    portal_target_set_count_by_sizes]

end ReducibleFlow.Formal

