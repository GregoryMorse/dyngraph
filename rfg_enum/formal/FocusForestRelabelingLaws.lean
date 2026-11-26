module
public import FocusForestChartColors

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {V : Type u} {W : Type w} {U : Type z}

open Classical

theorem transport_forest_identity (forest : RootedFocusForest V) :
    transportForest (LabelIso.identity V) forest = forest := by
  apply Subtype.ext
  funext v
  cases value : forest.val v <;> simp [transportForest, transportedFocus, LabelIso.identity, value]

theorem transport_forest_composition (first : LabelIso V W) (second : LabelIso W U)
    (forest : RootedFocusForest V) :
    transportForest (first.trans second) forest = transportForest second (transportForest first forest) := by
  apply Subtype.ext
  funext v
  change Option.map (fun x => second.forward (first.forward x))
      (forest.val (first.backward (second.backward v))) =
    Option.map second.forward (Option.map first.forward (forest.val (first.backward (second.backward v))))
  cases forest.val (first.backward (second.backward v)) <;> rfl

theorem transport_forest_roundtrip (labels : LabelIso V W) (forest : RootedFocusForest V) :
    transportForest labels.symm (transportForest labels forest) = forest := by
  apply Subtype.ext
  funext v
  change Option.map labels.backward (Option.map labels.forward (forest.val (labels.backward (labels.forward v)))) =
    forest.val v
  rw [labels.left_inverse]
  exact label_iso_option_roundtrip labels _

theorem focus_automorphism_iff_transport_fixed (forest : RootedFocusForest V) (labels : LabelIso V V) :
    FocusForestAutomorphism forest labels ↔ transportForest labels forest = forest := by
  constructor
  · intro preserves
    apply Subtype.ext
    funext v
    exact (preserves (labels.backward v)).trans (congrArg forest.val (labels.right_inverse v))
  · intro fixed v
    have values := congrArg (fun tree => tree.val (labels.forward v)) fixed
    simpa only [transportForest, transportedFocus, labels.left_inverse] using values

theorem transported_focus_up (labels : LabelIso V W) (forest : RootedFocusForest V) (v : V) :
    FocusIsUp (transportForest labels forest) (labels.forward v) ↔ FocusIsUp forest v := by
  simp only [FocusIsUp, transportForest, transportedFocus, labels.left_inverse]
  cases forest.val v <;> simp

theorem transported_focus_has_child (labels : LabelIso V W) (forest : RootedFocusForest V) (v : V) :
    FocusHasChild (transportForest labels forest) (labels.forward v) ↔ FocusHasChild forest v := by
  constructor
  · rintro ⟨c, edge⟩
    refine ⟨labels.backward c, ?_⟩
    have original := (transported_focus_some_iff labels forest c (labels.forward v)).mp edge
    simpa only [labels.left_inverse] using original
  · rintro ⟨c, edge⟩
    refine ⟨labels.forward c, (transported_focus_some_iff labels forest (labels.forward c) (labels.forward v)).mpr ?_⟩
    simpa only [labels.left_inverse] using edge

theorem transported_focus_chart_tag (labels : LabelIso V W) (forest : RootedFocusForest V) (v : V) :
    focusChartTag (transportForest labels forest) (labels.forward v) = focusChartTag forest v := by
  simp only [focusChartTag, transported_focus_up, transported_focus_has_child]

theorem focus_chart_action_preserves_image (forest : RootedFocusForest V) (targetTag : W → Bool × Bool)
    (member : ColoredSubgroupMember (focusForestAutomorphismSubgroup forest))
    (chart : ColoredLabelIso (focusChartTag forest) targetTag) :
    transportForest ((coloredSubgroupLabelAction (focusChartTag forest) targetTag
      (focusForestAutomorphismSubgroup forest)).act member chart).val forest =
        transportForest chart.val forest := by
  change transportForest (member.val.symm.trans chart.val) forest = _
  rw [transport_forest_composition,
    (focus_automorphism_iff_transport_fixed forest member.val.symm).mp
      (focus_automorphism_inverse forest member.val member.property)]

theorem focus_equal_chart_images_automorphism (forest : RootedFocusForest V) (targetTag : W → Bool × Bool)
    (first second : ColoredLabelIso (focusChartTag forest) targetTag)
    (same : transportForest first.val forest = transportForest second.val forest) :
    FocusForestAutomorphism forest (first.val.trans second.val.symm) := by
  apply (focus_automorphism_iff_transport_fixed forest _).mpr
  rw [transport_forest_composition, same, transport_forest_roundtrip]

/-- Equality of the actual transported focus maps is precisely the source
automorphism relation on their compatible labelings. -/
theorem focus_chart_orbit_iff_image (forest : RootedFocusForest V) (targetTag : W → Bool × Bool)
    (first second : ColoredLabelIso (focusChartTag forest) targetTag) :
    (∃ member : ColoredSubgroupMember (focusForestAutomorphismSubgroup forest),
      (coloredSubgroupLabelAction (focusChartTag forest) targetTag
        (focusForestAutomorphismSubgroup forest)).act member first = second) ↔
      transportForest first.val forest = transportForest second.val forest := by
  constructor
  · rintro ⟨member, moved⟩
    have preserved := focus_chart_action_preserves_image forest targetTag member first
    rw [moved] at preserved
    exact preserved.symm
  · intro same
    let member : ColoredSubgroupMember (focusForestAutomorphismSubgroup forest) :=
      ⟨first.val.trans second.val.symm, focus_equal_chart_images_automorphism forest targetTag first second same⟩
    refine ⟨member, ?_⟩
    apply Subtype.ext
    apply label_iso_ext
    intro v
    exact first.val.right_inverse (second.val.forward v)

end ReducibleFlow.Formal

