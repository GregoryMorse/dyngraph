module
public import FixedFocusAssemblyRelabeling
public import FocusGraftedAutomorphisms
public import NaturalFiniteImageSums

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem focus_equal_chart_tag_up (first second : RootedFocusForest C) (c : C)
    (same : focusChartTag first c = focusChartTag second c) : FocusIsUp first c ↔ FocusIsUp second c := by
  have bits := congrArg Prod.fst same
  by_cases old : FocusIsUp first c <;> by_cases new : FocusIsUp second c <;>
    simp_all [focusChartTag]

theorem focus_equal_chart_tag_child (first second : RootedFocusForest C) (c : C)
    (same : focusChartTag first c = focusChartTag second c) : FocusHasChild first c ↔ FocusHasChild second c := by
  have bits := congrArg Prod.snd same
  by_cases old : FocusHasChild first c <;> by_cases new : FocusHasChild second c <;>
    simp_all [focusChartTag]

noncomputable def focusMarkedShapeBetweenLabels (shape : RootedFocusForest C) (tag : C → Bool × Bool)
    (first second : FocusMarkedShapeFamily shape tag) : LabelIso C C :=
  (focusMarkedShapeChart shape tag first).val.symm.trans (focusMarkedShapeChart shape tag second).val

theorem focus_marked_shape_between_labels (shape : RootedFocusForest C) (tag : C → Bool × Bool)
    (first second : FocusMarkedShapeFamily shape tag) :
    transportForest (focusMarkedShapeBetweenLabels shape tag first second) first.val = second.val := by
  unfold focusMarkedShapeBetweenLabels
  rw [transport_forest_composition, ← focus_marked_shape_chart_spec shape tag first,
    transport_forest_roundtrip, focus_marked_shape_chart_spec shape tag second]

theorem focus_marked_shape_level_mass_constant (cones : FiniteListing C) (frees : FiniteListing F)
    (shape : RootedFocusForest C) (tag : C → Bool × Bool)
    (first second : FocusMarkedShapeFamily shape tag) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyOrbitKey C → Nat) :
    fixedFocusLevelKeyMass cones frees first.val allowed ret weight =
      fixedFocusLevelKeyMass cones frees second.val allowed ret weight := by
  exact fixed_focus_level_key_mass_relabel cones frees (focusMarkedShapeBetweenLabels shape tag first second)
    first.val second.val (focus_marked_shape_between_labels shape tag first second) allowed ret
    (fun c => focus_equal_chart_tag_child first.val second.val c
      ((first.property.2 c).trans (second.property.2 c).symm))
    (fun c => focus_equal_chart_tag_up first.val second.val c
      ((first.property.2 c).trans (second.property.2 c).symm)) weight

/-- A single actual assembly-family evaluation suffices for every
labeled focus map of this rooted shape with the fixed two-bit classes. -/
theorem focus_marked_shape_level_weighted_count (cones : FiniteListing C) (frees : FiniteListing F)
    (shape : RootedFocusForest C) (tag : C → Bool × Bool)
    (base : FocusMarkedShapeFamily shape tag) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyOrbitKey C → Nat) :
    ((focusMarkedShapeListing cones shape tag).elements.map (fun forest =>
      fixedFocusLevelKeyMass cones frees forest.val allowed ret weight)).sum =
        (focusMarkedShapeListing cones shape tag).elements.length *
          fixedFocusLevelKeyMass cones frees base.val allowed ret weight := by
  exact (congrArg List.sum (List.map_congr_left (fun forest _ =>
    focus_marked_shape_level_mass_constant cones frees shape tag forest base allowed ret weight))).trans
      (sum_map_constant _ _)

theorem focus_marked_shape_level_weighted_factorial_formula (cones : FiniteListing C) (frees : FiniteListing F)
    (shape : RootedFocusForest C) (tag : C → Bool × Bool)
    (same : ∀ i, (tagFiberListing cones (focusChartTag shape) i).elements.length =
      (tagFiberListing cones tag i).elements.length)
    (base : FocusMarkedShapeFamily shape tag) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyOrbitKey C → Nat) :
    ((focusMarkedShapeListing cones shape tag).elements.map (fun forest =>
      fixedFocusLevelKeyMass cones frees forest.val allowed ret weight)).sum =
        ((focusChartClassListing.elements.map (fun i => Factorial
          (tagFiberListing cones (focusChartTag shape) i).elements.length)).prod /
            (graftedTreeAutomorphismListing cones shape).elements.length) *
              fixedFocusLevelKeyMass cones frees base.val allowed ret weight := by
  rw [focus_marked_shape_level_weighted_count cones frees shape tag base allowed ret weight,
    focus_marked_shape_rooted_tree_formula cones cones shape tag same]

end ReducibleFlow.Formal

