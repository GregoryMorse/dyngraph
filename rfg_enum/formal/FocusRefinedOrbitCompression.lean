module
public import FocusCompleteOrbitCompression
public import PortalFocusOrbitCompression

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

abbrev FixedFocusEscapeAssembly (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :=
  {pair : FixedFocusLevelAssembly forest allowed ret × (F → Bool) //
    LevelFreeEscapeRule cones frees pair.1.val.val ret pair.2}

noncomputable def fixedFocusEscapeAssemblyListing (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :
    FiniteListing (FixedFocusEscapeAssembly cones frees forest allowed ret) :=
  subtypeListing (productListing (fixedFocusLevelAssemblyListing cones frees forest allowed ret)
    (functionListing frees boolListing false)) _

def transportFixedFocusEscapeAssembly (cones : FiniteListing C) (frees : FiniteListing F)
    (labels : LabelIso C C) (first second : RootedFocusForest C)
    (carried : transportForest labels first = second) (allowed : C → Prop) (ret : Option F)
    (targetPortals : ∀ c, ¬ allowed c → FocusHasChild second c)
    (assembly : FixedFocusEscapeAssembly cones frees first allowed ret) :
    FixedFocusEscapeAssembly cones frees second allowed ret :=
  ⟨(transportAdmissibleFocusAssembly labels first second carried allowed ret targetPortals assembly.val.1, assembly.val.2),
    (level_transport_escape_rule cones cones frees labels assembly.val.1.val.val ret assembly.val.2).mpr assembly.property⟩

def fixedFocusEscapeAssemblyLabels (cones : FiniteListing C) (frees : FiniteListing F)
    (labels : LabelIso C C) (first second : RootedFocusForest C)
    (carried : transportForest labels first = second) (allowed : C → Prop) (ret : Option F)
    (sourcePortals : ∀ c, ¬ allowed c → FocusHasChild first c)
    (targetPortals : ∀ c, ¬ allowed c → FocusHasChild second c) :
    LabelIso (FixedFocusEscapeAssembly cones frees first allowed ret)
      (FixedFocusEscapeAssembly cones frees second allowed ret) where
  forward := transportFixedFocusEscapeAssembly cones frees labels first second carried allowed ret targetPortals
  backward := transportFixedFocusEscapeAssembly cones frees labels.symm second first
    (focus_transport_reverse labels first second carried) allowed ret sourcePortals
  left_inverse := fun assembly => Subtype.ext (Prod.ext
    (Subtype.ext (Subtype.ext (level_transport_roundtrip labels assembly.val.1.val.val))) rfl)
  right_inverse := fun assembly => Subtype.ext (Prod.ext
    (Subtype.ext (Subtype.ext (level_transport_roundtrip labels.symm assembly.val.1.val.val))) rfl)

noncomputable def fixedFocusLevelRefinedMass (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) : Nat :=
  ((fixedFocusEscapeAssemblyListing cones frees forest allowed ret).elements.map (fun assembly =>
    weight (levelAssemblyOrbitKey cones frees assembly.val.1.val.val ret,
      levelFreeRefinedMultiset cones frees assembly.val.1.val.val assembly.val.2 ret))).sum

theorem admissible_focus_refined_mass_relabel (cones : FiniteListing C) (frees : FiniteListing F)
    (labels : LabelIso C C) (first second : RootedFocusForest C)
    (carried : transportForest labels first = second) (allowed : C → Prop) (ret : Option F)
    (sourcePortals : ∀ c, ¬ allowed c → FocusHasChild first c)
    (targetPortals : ∀ c, ¬ allowed c → FocusHasChild second c)
    (sameUp : ∀ c, FocusIsUp first c ↔ FocusIsUp second c)
    (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) :
    fixedFocusLevelRefinedMass cones frees first allowed ret weight =
      fixedFocusLevelRefinedMass cones frees second allowed ret weight := by
  apply weighted_sum_relabel _ _
    (fixedFocusEscapeAssemblyLabels cones frees labels first second carried allowed ret sourcePortals targetPortals)
  intro assembly
  change weight (levelAssemblyOrbitKey cones frees assembly.val.1.val.val ret,
    levelFreeRefinedMultiset cones frees assembly.val.1.val.val assembly.val.2 ret) =
      weight (levelAssemblyOrbitKey cones frees
        (transportAdmissibleFocusAssembly labels first second carried allowed ret targetPortals assembly.val.1).val.val ret,
        levelFreeRefinedMultiset cones frees
          (transportLevelAssemblyData labels assembly.val.1.val.val) assembly.val.2 ret)
  rw [admissible_focus_transport_orbit_key cones frees labels first second carried allowed ret targetPortals sameUp,
    level_transport_free_refined_multiset cones cones frees labels assembly.val.1.val.val assembly.val.2 ret]

theorem focus_refined_mass_zero_without_portals (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat)
    (missing : ¬ ∀ c, ¬ allowed c → FocusHasChild forest c) :
    fixedFocusLevelRefinedMass cones frees forest allowed ret weight = 0 := by
  have empty : (fixedFocusEscapeAssemblyListing cones frees forest allowed ret).elements = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro assembly _
    apply missing
    intro c forbidden
    obtain ⟨a, edge⟩ := assembly.val.1.val.property.2.2.2.1 c forbidden
    refine ⟨a, ?_⟩
    change forest.val a = some c
    rw [← assembly.val.1.property]
    exact edge
  unfold fixedFocusLevelRefinedMass
  rw [empty]
  rfl

theorem focus_orbit_tag_refined_mass_constant (cones : FiniteListing C) (frees : FiniteListing F)
    (first second : RootedFocusForest C) (same : focusOrbitTag first = focusOrbitTag second)
    (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) :
    fixedFocusLevelRefinedMass cones frees first allowed ret weight =
      fixedFocusLevelRefinedMass cones frees second allowed ret weight := by
  have shapes : focusShapeClass first = focusShapeClass second := congrArg Prod.fst same
  obtain ⟨labels, carried⟩ := Quotient.exact shapes
  have tags : focusChartTag first = focusChartTag second := congrArg Prod.snd same
  have sameTargeted := fun c => focus_equal_chart_tag_child first second c (congrFun tags c)
  by_cases firstPortals : ∀ c, ¬ allowed c → FocusHasChild first c
  · exact admissible_focus_refined_mass_relabel cones frees labels first second carried allowed ret firstPortals
      (fun c forbidden => (sameTargeted c).mp (firstPortals c forbidden))
      (fun c => focus_equal_chart_tag_up first second c (congrFun tags c)) weight
  · have secondMissing : ¬ ∀ c, ¬ allowed c → FocusHasChild second c :=
      fun secondPortals => firstPortals (fun c forbidden => (sameTargeted c).mpr (secondPortals c forbidden))
    rw [focus_refined_mass_zero_without_portals cones frees first allowed ret weight firstPortals,
      focus_refined_mass_zero_without_portals cones frees second allowed ret weight secondMissing]

theorem complete_focus_refined_orbit_compression (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) :
    ((forestListing cones).elements.map (fun forest =>
      fixedFocusLevelRefinedMass cones frees forest allowed ret weight)).sum =
      ((finiteTagImageListing (forestListing cones) (@focusOrbitTag C)).elements.map (fun image =>
        focusShapeLabelMultiplicity cones (finiteTagImageRepresentative (@focusOrbitTag C) image) *
          fixedFocusLevelRefinedMass cones frees (finiteTagImageRepresentative (@focusOrbitTag C) image)
            allowed ret weight)).sum := by
  rw [finite_tag_image_weighted_sum (forestListing cones) (@focusOrbitTag C)
    (fun forest => fixedFocusLevelRefinedMass cones frees forest allowed ret weight)
    (fun first second same => focus_orbit_tag_refined_mass_constant cones frees first second same allowed ret weight)]
  exact congrArg List.sum (List.map_congr_left (fun image _ => by
    rw [focus_orbit_image_fiber_count cones image]; rfl))

theorem focus_marked_shape_refined_weighted_factorial (cones : FiniteListing C) (frees : FiniteListing F)
    (shape : RootedFocusForest C) (tag : C → Bool × Bool)
    (same : ∀ i, (tagFiberListing cones (focusChartTag shape) i).elements.length =
      (tagFiberListing cones tag i).elements.length)
    (base : FocusMarkedShapeFamily shape tag) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) :
    ((focusMarkedShapeListing cones shape tag).elements.map (fun forest =>
      fixedFocusLevelRefinedMass cones frees forest.val allowed ret weight)).sum =
        focusShapeLabelMultiplicity cones shape * fixedFocusLevelRefinedMass cones frees base.val allowed ret weight := by
  have each : ∀ forest : FocusMarkedShapeFamily shape tag,
      fixedFocusLevelRefinedMass cones frees forest.val allowed ret weight =
        fixedFocusLevelRefinedMass cones frees base.val allowed ret weight := by
    intro forest
    apply focus_orbit_tag_refined_mass_constant cones frees forest.val base.val
    apply Prod.ext
    · exact Quotient.sound ⟨focusMarkedShapeBetweenLabels shape tag forest base,
        focus_marked_shape_between_labels shape tag forest base⟩
    · exact funext (fun c => (forest.property.2 c).trans (base.property.2 c).symm)
  have uniform := congrArg List.sum (List.map_congr_left
    (l := (focusMarkedShapeListing cones shape tag).elements) (fun forest _ => each forest))
  refine uniform.trans ((sum_map_constant _ _).trans ?_)
  rw [focus_marked_shape_rooted_tree_formula cones cones shape tag same]
  rfl

theorem portal_focus_representative_refined_mass (cones : FiniteListing C) (frees : FiniteListing F)
    (up allowed : C → Prop) (inside outside : Nat)
    (base : PortalTargetSet cones up (fun c => ¬ allowed c) inside outside)
    (shape : RootedFocusForest C) (tags : ∀ c, focusChartTag shape c = portalTargetTag up base.val c)
    (targeted : PortalTargetSet cones up (fun c => ¬ allowed c) inside outside)
    (ret : Option F) (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) :
    fixedFocusLevelRefinedMass cones frees
      (portalFocusShapeRepresentative cones up allowed inside outside base shape tags targeted).val allowed ret weight =
        fixedFocusLevelRefinedMass cones frees shape allowed ret weight := by
  let chart := equalColorSizeLabels cones cones (focusChartTag shape) (portalTargetTag up targeted.val)
    (portal_focus_compatible_classes cones up allowed inside outside base shape tags targeted)
  let moved := portalFocusShapeRepresentative cones up allowed inside outside base shape tags targeted
  have image : transportForest chart.val shape = moved.val := rfl
  have firstPortals : ∀ c, ¬ allowed c → FocusHasChild shape c := fun c forbidden =>
    (focus_portal_tag_targeted shape up base.val tags c).mpr (base.property.1 c forbidden)
  have secondPortals : ∀ c, ¬ allowed c → FocusHasChild moved.val c := fun c forbidden =>
    (focus_portal_tag_targeted moved.val up targeted.val moved.property.2 c).mpr (targeted.property.1 c forbidden)
  exact (admissible_focus_refined_mass_relabel cones frees chart.val shape moved.val image allowed ret
    firstPortals secondPortals (fun c => (focus_portal_tag_up shape up base.val tags c).trans
      (focus_portal_tag_up moved.val up targeted.val moved.property.2 c).symm) weight).symm

theorem portal_filtered_focus_refined_weighted_count (cones : FiniteListing C) (frees : FiniteListing F)
    (up allowed : C → Prop) (inside outside : Nat)
    (base : PortalTargetSet cones up (fun c => ¬ allowed c) inside outside)
    (shape : RootedFocusForest C) (tags : ∀ c, focusChartTag shape c = portalTargetTag up base.val c)
    (ret : Option F) (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) :
    ((portalTargetSetListing cones up (fun c => ¬ allowed c) inside outside).elements.map (fun targeted =>
      ((focusMarkedShapeListing cones shape (portalTargetTag up targeted.val)).elements.map (fun forest =>
        fixedFocusLevelRefinedMass cones frees forest.val allowed ret weight)).sum)).sum =
      finiteCardinality ⟨portalTargetSetListing cones up (fun c => ¬ allowed c) inside outside⟩ *
        focusShapeLabelMultiplicity cones shape * fixedFocusLevelRefinedMass cones frees shape allowed ret weight := by
  have each : ∀ targeted : PortalTargetSet cones up (fun c => ¬ allowed c) inside outside,
      ((focusMarkedShapeListing cones shape (portalTargetTag up targeted.val)).elements.map (fun forest =>
        fixedFocusLevelRefinedMass cones frees forest.val allowed ret weight)).sum =
        focusShapeLabelMultiplicity cones shape * fixedFocusLevelRefinedMass cones frees shape allowed ret weight := by
    intro targeted
    rw [focus_marked_shape_refined_weighted_factorial cones frees shape (portalTargetTag up targeted.val)
      (portal_focus_compatible_classes cones up allowed inside outside base shape tags targeted)
      (portalFocusShapeRepresentative cones up allowed inside outside base shape tags targeted) allowed ret weight,
      portal_focus_representative_refined_mass cones frees up allowed inside outside base shape tags targeted ret weight]
  have uniform := congrArg List.sum (List.map_congr_left
    (l := (portalTargetSetListing cones up (fun c => ¬ allowed c) inside outside).elements)
    (fun targeted _ => each targeted))
  refine uniform.trans ((sum_map_constant _ _).trans ?_)
  rw [cardinality_from_listing _ (portalTargetSetListing cones up (fun c => ¬ allowed c) inside outside), Nat.mul_assoc]

end ReducibleFlow.Formal

