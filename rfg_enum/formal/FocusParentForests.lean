module
public import FocusForest
public import RootedForestAssignments

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- The vertices with a present focus value are precisely the nonroots. -/
def focusNonroots (forest : RootedFocusForest V) (v : V) : Prop :=
  forest.val v ≠ none

def focusTotalParent (forest : RootedFocusForest V) (v : V) : V :=
  (forest.val v).getD v

theorem focus_parent_arc_iff (forest : RootedFocusForest V) (a b : V) :
    (focusNonroots forest b ∧ a = focusTotalParent forest b) ↔ ForestArc forest b a := by
  cases value : forest.val b with
  | none => simp [focusNonroots, focusTotalParent, ForestArc, value]
  | some p => simp [focusNonroots, focusTotalParent, ForestArc, value, Eq.comm]

def focusParentForest (forest : RootedFocusForest V) : ParentForest V (focusNonroots forest) where
  parent := focusTotalParent forest
  fixed := by
    intro v root
    have absent : forest.val v = none := Classical.byContradiction root
    simp [focusTotalParent, absent]
  acyclic := by
    intro a b edge back
    exact forest.property b a ((focus_parent_arc_iff forest a b).mp edge)
      (reach_reverse (reach_mono (fun x y arc => (focus_parent_arc_iff forest x y).mp arc) back))

noncomputable def parentFocusForest {selected : V → Prop} (forest : ParentForest V selected) :
    RootedFocusForest V := by
  classical
  refine ⟨fun v => if selected v then some (forest.parent v) else none, ?_⟩
  have arcs : ∀ a b,
      (if selected a then some (forest.parent a) else none) = some b ↔
        ParentForestArc forest b a := by
    intro a b
    by_cases chosen : selected a
    · simp [chosen, ParentForestArc, Eq.comm]
    · simp [chosen, ParentForestArc]
  intro a b edge back
  exact forest.acyclic b a ((arcs a b).mp edge)
    (reach_reverse (reach_mono (fun x y arc => (arcs x y).mp arc) back))

theorem parent_focus_arc_iff {selected : V → Prop} (forest : ParentForest V selected) (a b : V) :
    ForestArc (parentFocusForest forest) a b ↔ ParentForestArc forest b a := by
  classical
  by_cases chosen : selected a
  · simp [ForestArc, parentFocusForest, ParentForestArc, chosen, Eq.comm]
  · simp [ForestArc, parentFocusForest, ParentForestArc, chosen]

theorem option_present_rebuild (value : Option V) (defaultValue : V) [Decidable (value ≠ none)] :
    (if value ≠ none then some (value.getD defaultValue) else none) = value := by
  classical
  cases value <;> simp

theorem focus_parent_focus_inverse (forest : RootedFocusForest V) :
    parentFocusForest (focusParentForest forest) = forest := by
  classical
  apply Subtype.ext
  funext v
  simp only [parentFocusForest, focusParentForest, focusNonroots, focusTotalParent]
  exact @option_present_rebuild V (forest.val v) v (Classical.propDecidable _)

abbrev AllParentForests (V : Type u) := Sigma (fun selected : V → Prop => ParentForest V selected)

def focusAllParents (forest : RootedFocusForest V) : AllParentForests V :=
  ⟨focusNonroots forest, focusParentForest forest⟩

noncomputable def allParentsFocus (data : AllParentForests V) : RootedFocusForest V :=
  parentFocusForest data.snd

theorem all_parent_forests_ext (first second : AllParentForests V)
    (sameSelected : first.fst = second.fst)
    (sameParent : first.snd.parent = second.snd.parent) : first = second := by
  rcases first with ⟨selected, forest⟩
  rcases second with ⟨other, second⟩
  dsimp only at sameSelected sameParent
  cases sameSelected
  exact congrArg (Sigma.mk selected) (parent_forest_ext sameParent)

theorem parent_focus_nonroots {selected : V → Prop} (forest : ParentForest V selected) :
    focusNonroots (parentFocusForest forest) = selected := by
  classical
  funext v
  apply propext
  by_cases chosen : selected v
  · simp [focusNonroots, parentFocusForest, chosen]
  · simp [focusNonroots, parentFocusForest, chosen]

theorem parent_focus_total_parent {selected : V → Prop} (forest : ParentForest V selected) :
    focusTotalParent (parentFocusForest forest) = forest.parent := by
  classical
  funext v
  by_cases chosen : selected v
  · simp [focusTotalParent, parentFocusForest, chosen]
  · simpa [focusTotalParent, parentFocusForest, chosen] using (forest.fixed v chosen).symm

theorem all_parents_focus_inverse (data : AllParentForests V) :
    focusAllParents (allParentsFocus data) = data := by
  rcases data with ⟨selected, forest⟩
  have selectedEq := parent_focus_nonroots forest
  have parentEq := parent_focus_total_parent forest
  exact all_parent_forests_ext _ _ selectedEq parentEq

noncomputable def focusParentLabels (V : Type u) : LabelIso (RootedFocusForest V) (AllParentForests V) :=
  ⟨focusAllParents, allParentsFocus, focus_parent_focus_inverse, all_parents_focus_inverse⟩

/-- Branching is transported exactly, so a component decomposition preserves
the weight-two choice at every vertex with at least two children. -/
def ParentForestBranch {selected : V → Prop} (forest : ParentForest V selected) (v : V) : Prop :=
  ∃ d e, d ≠ e ∧ ParentForestArc forest v d ∧ ParentForestArc forest v e

theorem focus_parent_branch_iff (forest : RootedFocusForest V) (v : V) :
    ParentForestBranch (focusParentForest forest) v ↔ ForestBranch forest v := by
  constructor
  · rintro ⟨d, e, different, first, second⟩
    exact ⟨d, e, different, (focus_parent_arc_iff forest v d).mp first,
      (focus_parent_arc_iff forest v e).mp second⟩
  · rintro ⟨d, e, different, first, second⟩
    exact ⟨d, e, different, (focus_parent_arc_iff forest v d).mpr first,
      (focus_parent_arc_iff forest v e).mpr second⟩

theorem parent_focus_branch_iff {selected : V → Prop} (forest : ParentForest V selected) (v : V) :
    ForestBranch (parentFocusForest forest) v ↔ ParentForestBranch forest v := by
  constructor
  · rintro ⟨d, e, different, first, second⟩
    exact ⟨d, e, different, (parent_focus_arc_iff forest d v).mp first,
      (parent_focus_arc_iff forest e v).mp second⟩
  · rintro ⟨d, e, different, first, second⟩
    exact ⟨d, e, different, (parent_focus_arc_iff forest d v).mpr first,
      (parent_focus_arc_iff forest e v).mpr second⟩

end ReducibleFlow.Formal

