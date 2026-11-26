module
public import FocusForestRelabelingLaws

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

open Classical

/-- Independently specified actual focus maps: the given rooted shape,
and the prescribed UP/nonempty-child color of every labeled vertex. -/
def FocusShapeWithTags (shape : RootedFocusForest V) (targetTag : W → Bool × Bool)
    (forest : RootedFocusForest W) : Prop :=
  (∃ labels : LabelIso V W, transportForest labels shape = forest) ∧
    ∀ w, focusChartTag forest w = targetTag w

abbrev FocusMarkedShapeFamily (shape : RootedFocusForest V) (targetTag : W → Bool × Bool) :=
  {forest : RootedFocusForest W // FocusShapeWithTags shape targetTag forest}

noncomputable def focusMarkedShapeListing (target : FiniteListing W) (shape : RootedFocusForest V)
    (targetTag : W → Bool × Bool) : FiniteListing (FocusMarkedShapeFamily shape targetTag) :=
  subtypeListing (forestListing target) (FocusShapeWithTags shape targetTag)

noncomputable def focusChartMarkedShape (shape : RootedFocusForest V) (targetTag : W → Bool × Bool)
    (chart : ColoredLabelIso (focusChartTag shape) targetTag) : FocusMarkedShapeFamily shape targetTag :=
  ⟨transportForest chart.val shape, ⟨chart.val, rfl⟩, by
    intro w
    rw [← chart.val.right_inverse w]
    exact (transported_focus_chart_tag chart.val shape (chart.val.backward w)).trans
      (chart.property (chart.val.backward w)).symm⟩

theorem focus_marked_shape_has_chart (shape : RootedFocusForest V) (targetTag : W → Bool × Bool)
    (forest : FocusMarkedShapeFamily shape targetTag) :
    ∃ chart : ColoredLabelIso (focusChartTag shape) targetTag, transportForest chart.val shape = forest.val := by
  obtain ⟨labels, image⟩ := forest.property.1
  have compatible : ∀ v, targetTag (labels.forward v) = focusChartTag shape v := by
    intro v
    have sameTag := congrArg (fun tree => focusChartTag tree (labels.forward v)) image
    exact (forest.property.2 (labels.forward v)).symm.trans
      (sameTag.symm.trans (transported_focus_chart_tag labels shape v))
  exact ⟨⟨labels, compatible⟩, image⟩

noncomputable def focusMarkedShapeChart (shape : RootedFocusForest V) (targetTag : W → Bool × Bool)
    (forest : FocusMarkedShapeFamily shape targetTag) : ColoredLabelIso (focusChartTag shape) targetTag :=
  Classical.choose (focus_marked_shape_has_chart shape targetTag forest)

theorem focus_marked_shape_chart_spec (shape : RootedFocusForest V) (targetTag : W → Bool × Bool)
    (forest : FocusMarkedShapeFamily shape targetTag) :
    transportForest (focusMarkedShapeChart shape targetTag forest).val shape = forest.val :=
  Classical.choose_spec (focus_marked_shape_has_chart shape targetTag forest)

noncomputable def focusMarkedShapeOrbitLabels (shape : RootedFocusForest V) (targetTag : W → Bool × Bool) :
    LabelIso (GroupActionOrbit (coloredSubgroupLabelAction (focusChartTag shape) targetTag
        (focusForestAutomorphismSubgroup shape))) (FocusMarkedShapeFamily shape targetTag) where
  forward := Quotient.lift (focusChartMarkedShape shape targetTag) (by
    intro first second related
    apply Subtype.ext
    exact (focus_chart_orbit_iff_image shape targetTag first second).mp related)
  backward := fun forest => groupActionOrbitClass (coloredSubgroupLabelAction (focusChartTag shape) targetTag
    (focusForestAutomorphismSubgroup shape)) (focusMarkedShapeChart shape targetTag forest)
  left_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h chart =>
      apply (group_action_orbit_class_equal _ _ _).mpr
      apply (focus_chart_orbit_iff_image shape targetTag _ chart).mpr
      exact focus_marked_shape_chart_spec shape targetTag (focusChartMarkedShape shape targetTag chart)
  right_inverse := by
    intro forest
    apply Subtype.ext
    exact focus_marked_shape_chart_spec shape targetTag forest

/-- Distinct compatible labelings modulo actual source automorphisms are
in exact bijection with the literal labeled focus maps of the given shape. -/
theorem focus_marked_shape_orbit_count (source : FiniteListing V) (target : FiniteListing W)
    (shape : RootedFocusForest V) (targetTag : W → Bool × Bool)
    (base : ColoredLabelIso (focusChartTag shape) targetTag) :
    (focusMarkedShapeListing target shape targetTag).elements.length =
      (coloredSubgroupOrbitListing source (focusChartTag shape) targetTag base
        (focusForestAutomorphismSubgroup shape)).elements.length := by
  let labels := focusMarkedShapeOrbitLabels shape targetTag
  exact (bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse).symm

theorem focus_marked_shape_factorial_formula (source : FiniteListing V) (target : FiniteListing W)
    (shape : RootedFocusForest V) (targetTag : W → Bool × Bool)
    (base : ColoredLabelIso (focusChartTag shape) targetTag) :
    (focusMarkedShapeListing target shape targetTag).elements.length =
      (focusChartClassListing.elements.map (fun i => Factorial
        (tagFiberListing source (focusChartTag shape) i).elements.length)).prod /
          (coloredSubgroupListing source (focusChartTag shape) (focusForestAutomorphismSubgroup shape)).elements.length := by
  rw [focus_marked_shape_orbit_count source target shape targetTag base]
  exact colored_subgroup_orbit_factorial_formula source focusChartClassListing
    (focusChartTag shape) targetTag base (focusForestAutomorphismSubgroup shape)

theorem focus_marked_shape_factorial_formula_equal_classes (source : FiniteListing V) (target : FiniteListing W)
    (shape : RootedFocusForest V) (targetTag : W → Bool × Bool)
    (same : ∀ i, (tagFiberListing source (focusChartTag shape) i).elements.length =
      (tagFiberListing target targetTag i).elements.length) :
    (focusMarkedShapeListing target shape targetTag).elements.length =
      (focusChartClassListing.elements.map (fun i => Factorial
        (tagFiberListing source (focusChartTag shape) i).elements.length)).prod /
          (coloredSubgroupListing source (focusChartTag shape) (focusForestAutomorphismSubgroup shape)).elements.length :=
  focus_marked_shape_factorial_formula source target shape targetTag
    (equalColorSizeLabels source target (focusChartTag shape) targetTag same)

end ReducibleFlow.Formal

