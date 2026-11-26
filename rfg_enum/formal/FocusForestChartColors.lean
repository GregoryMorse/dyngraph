module
public import ColoredLabelQuotients
public import FocusTreeGrafting
public import FocusTreeRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def FocusIsUp (forest : RootedFocusForest V) (v : V) : Prop := forest.val v = none

def FocusHasChild (forest : RootedFocusForest V) (v : V) : Prop :=
  ∃ c, ForestArc forest c v

noncomputable def focusChartTag (forest : RootedFocusForest V) (v : V) : Bool × Bool :=
  (decide (FocusIsUp forest v), decide (FocusHasChild forest v))

def focusChartClassListing : FiniteListing (Bool × Bool) := productListing boolListing boolListing

def FocusForestAutomorphism (forest : RootedFocusForest V) (labels : LabelIso V V) : Prop :=
  ∀ v, Option.map labels.forward (forest.val v) = forest.val (labels.forward v)

theorem focus_automorphism_arc (forest : RootedFocusForest V) (labels : LabelIso V V)
    (preserves : FocusForestAutomorphism forest labels) (a b : V) :
    ForestArc forest (labels.forward a) (labels.forward b) ↔ ForestArc forest a b := by
  constructor
  · intro edge
    have mapped := (preserves a).trans edge
    have original := (label_iso_option_some labels (forest.val a) (labels.forward b)).mp mapped
    simpa only [labels.left_inverse, ForestArc] using original
  · intro edge
    exact (preserves a).symm.trans (congrArg (Option.map labels.forward) edge)

theorem focus_automorphism_up (forest : RootedFocusForest V) (labels : LabelIso V V)
    (preserves : FocusForestAutomorphism forest labels) (v : V) :
    FocusIsUp forest (labels.forward v) ↔ FocusIsUp forest v := by
  cases value : forest.val v <;> simp [FocusIsUp, ← preserves v, value]

theorem focus_automorphism_has_child (forest : RootedFocusForest V) (labels : LabelIso V V)
    (preserves : FocusForestAutomorphism forest labels) (v : V) :
    FocusHasChild forest (labels.forward v) ↔ FocusHasChild forest v := by
  constructor
  · rintro ⟨c, edge⟩
    refine ⟨labels.backward c, (focus_automorphism_arc forest labels preserves (labels.backward c) v).mp ?_⟩
    simpa only [labels.right_inverse] using edge
  · rintro ⟨c, edge⟩
    exact ⟨labels.forward c, (focus_automorphism_arc forest labels preserves c v).mpr edge⟩

theorem focus_automorphism_chart_tag (forest : RootedFocusForest V) (labels : LabelIso V V)
    (preserves : FocusForestAutomorphism forest labels) (v : V) :
    focusChartTag forest (labels.forward v) = focusChartTag forest v := by
  simp only [focusChartTag, focus_automorphism_up forest labels preserves v,
    focus_automorphism_has_child forest labels preserves v]

theorem focus_automorphism_identity (forest : RootedFocusForest V) :
    FocusForestAutomorphism forest (LabelIso.identity V) := by
  intro v
  cases value : forest.val v <;> simp [LabelIso.identity, value]

theorem focus_automorphism_compose (forest : RootedFocusForest V) (first second : LabelIso V V)
    (firstGood : FocusForestAutomorphism forest first) (secondGood : FocusForestAutomorphism forest second) :
    FocusForestAutomorphism forest (second.trans first) := by
  intro v
  have maps : Option.map (second.trans first).forward (forest.val v) =
      Option.map first.forward (Option.map second.forward (forest.val v)) := by
    cases forest.val v <;> rfl
  exact maps.trans ((congrArg (Option.map first.forward) (secondGood v)).trans
    (firstGood (second.forward v)))

theorem focus_automorphism_inverse (forest : RootedFocusForest V) (labels : LabelIso V V)
    (preserves : FocusForestAutomorphism forest labels) : FocusForestAutomorphism forest labels.symm := by
  intro v
  have forward := preserves (labels.backward v)
  rw [labels.right_inverse] at forward
  have restored := congrArg (Option.map labels.backward) forward
  rw [label_iso_option_roundtrip] at restored
  exact restored.symm

noncomputable def focusForestAutomorphismSubgroup (forest : RootedFocusForest V) :
    ColoredPermutationSubgroup (focusChartTag forest) where
  member := FocusForestAutomorphism forest
  preserves := focus_automorphism_chart_tag forest
  identity := focus_automorphism_identity forest
  compose := focus_automorphism_compose forest
  invert := focus_automorphism_inverse forest

theorem grafted_tree_up_bit (vertices : FiniteListing V) (forest : RootedFocusForest V) (v : V) :
    (focusTreeGraft vertices forest).parent (.inr v) = .inl () ↔ FocusIsUp forest v := by
  cases value : forest.val v <;> simp [focusTreeGraft, focusGraftParent, FocusIsUp, value]

theorem grafted_tree_has_child (vertices : FiniteListing V) (forest : RootedFocusForest V) (v : V) :
    (∃ child, TreeChild (focusTreeGraft vertices forest) (.inr v) child) ↔ FocusHasChild forest v := by
  constructor
  · rintro ⟨child, different, parent⟩
    cases child with
    | inl rootUnit => cases rootUnit; exact False.elim (different rfl)
    | inr c => exact ⟨c, (focus_graft_internal_arc forest v c).mp ⟨different, parent.symm⟩⟩
  · rintro ⟨c, edge⟩
    have arc := (focus_graft_internal_arc forest v c).mpr edge
    exact ⟨.inr c, arc.1, arc.2.symm⟩

/-- The two color bits are exactly the parent-is-exit and nonempty-child
bits of the genuine grafted rooted tree, not branch-of-size-at-least-two bits. -/
theorem grafted_tree_chart_tag (vertices : FiniteListing V) (forest : RootedFocusForest V) (v : V) :
    (decide ((focusTreeGraft vertices forest).parent (.inr v) = .inl ()),
      decide (∃ child, TreeChild (focusTreeGraft vertices forest) (.inr v) child)) = focusChartTag forest v := by
  simp only [grafted_tree_up_bit, grafted_tree_has_child, focusChartTag]

end ReducibleFlow.Formal

