module
public import SingleRootFocusTrees

@[expose] public section

namespace ReducibleFlow.Formal

open Classical

universe u
variable {V : Type u}

def FocusHasOneRoot (forest : RootedFocusForest V) : Prop := ∃ root, FocusOnlyRoot forest root

abbrev OneRootFocusFamily (V : Type u) := {forest : RootedFocusForest V // FocusHasOneRoot forest}
abbrev PointedOnlyRootForests (V : Type u) := Sigma (fun root : V => OnlyRootFocusFamily V root)

noncomputable def onlyRootFocusListing (vertices : FiniteListing V) (root : V) :
    FiniteListing (OnlyRootFocusFamily V root) := subtypeListing (forestListing vertices) _

noncomputable def oneRootFocusListing (vertices : FiniteListing V) : FiniteListing (OneRootFocusFamily V) :=
  subtypeListing (forestListing vertices) _

noncomputable def pointedOnlyRootListing (vertices : FiniteListing V) : FiniteListing (PointedOnlyRootForests V) :=
  sigmaListing vertices (onlyRootFocusListing vertices)

def pointedOnlyRootForget (data : PointedOnlyRootForests V) : OneRootFocusFamily V :=
  ⟨data.snd.val, data.fst, data.snd.property⟩

noncomputable def oneRootFocusPoint (data : OneRootFocusFamily V) : PointedOnlyRootForests V :=
  ⟨Classical.choose data.property, ⟨data.val, Classical.choose_spec data.property⟩⟩

theorem pointed_only_root_ext (first second : PointedOnlyRootForests V)
    (same : first.snd.val = second.snd.val) : first = second := by
  have roots : first.fst = second.fst :=
    (first.snd.property.2 second.fst (same ▸ second.snd.property.1)).symm
  rcases first with ⟨firstRoot, first⟩
  rcases second with ⟨secondRoot, second⟩
  cases roots
  exact congrArg (Sigma.mk firstRoot) (Subtype.ext same)

theorem one_root_point_forget_inverse (data : PointedOnlyRootForests V) :
    oneRootFocusPoint (pointedOnlyRootForget data) = data :=
  pointed_only_root_ext _ _ rfl

theorem one_root_forget_point_inverse (data : OneRootFocusFamily V) :
    pointedOnlyRootForget (oneRootFocusPoint data) = data := Subtype.ext rfl

noncomputable def oneRootPointLabels (V : Type u) : LabelIso (OneRootFocusFamily V) (PointedOnlyRootForests V) :=
  ⟨oneRootFocusPoint, pointedOnlyRootForget, one_root_forget_point_inverse, one_root_point_forget_inverse⟩

theorem only_root_weighted_tree_sum (vertices : FiniteListing V) (root : V) :
    ((onlyRootFocusListing vertices root).elements.map (fun forest =>
      finiteCardinality ⟨forestDirectListing vertices forest.val⟩)).sum = weightedFocusTreeCount vertices root := by
  have moved := weighted_sum_relabel (rootedParentTreeListing vertices root)
    (onlyRootFocusListing vertices root) (rootedTreeFocusLabels vertices root)
    (fun tree => finiteCardinality ⟨treeDirectListing vertices tree⟩)
    (fun forest => finiteCardinality ⟨forestDirectListing vertices forest.val⟩)
    (single_root_direct_count vertices)
  exact moved.symm

/-- The one-component forest content is exactly the pointed rooted-tree
content, including the choice of its unique root and every direct bit. -/
theorem one_root_focus_weighted_count (vertices : FiniteListing V) :
    ((oneRootFocusListing vertices).elements.map (fun forest =>
      finiteCardinality ⟨forestDirectListing vertices forest.val⟩)).sum =
      FocusTreeNumber vertices.elements.length := by
  have moved := weighted_sum_relabel (oneRootFocusListing vertices) (pointedOnlyRootListing vertices)
    (oneRootPointLabels V) (fun forest => finiteCardinality ⟨forestDirectListing vertices forest.val⟩)
    (fun data => finiteCardinality ⟨forestDirectListing vertices data.snd.val⟩) (fun _ => rfl)
  refine moved.trans ?_
  unfold pointedOnlyRootListing
  rw [weighted_sigma_sum]
  have changed := congrArg List.sum (List.map_congr_left
    (l := vertices.elements) (fun root _ => only_root_weighted_tree_sum vertices root))
  exact changed.trans (weighted_focus_tree_root_sum vertices)

theorem one_root_focus_not_two (forest : RootedFocusForest V) (one : FocusHasOneRoot forest) :
    ¬ FocusHasTwoRoots forest := by
  obtain ⟨root, onlyRoot⟩ := one
  rintro ⟨d, e, different, first, second⟩
  exact different ((onlyRoot.2 d first).trans (onlyRoot.2 e second).symm)

theorem nonempty_focus_one_or_two (vertices : FiniteListing V) (nonempty : Nonempty V)
    (forest : RootedFocusForest V) : FocusHasOneRoot forest ↔ ¬ FocusHasTwoRoots forest := by
  constructor
  · exact one_root_focus_not_two forest
  · intro notTwo
    obtain ⟨root, absent⟩ := forest_has_up vertices forest nonempty
    refine ⟨root, absent, fun v atRoot => ?_⟩
    exact Classical.byContradiction (fun different => notTwo ⟨v, root, different, atRoot, absent⟩)

theorem non_two_root_focus_weighted_count (vertices : FiniteListing V) (nonempty : Nonempty V) :
    ((forestListing vertices).elements.map (fun forest =>
      if ¬ FocusHasTwoRoots forest then finiteCardinality ⟨forestDirectListing vertices forest⟩ else 0)).sum =
      FocusTreeNumber vertices.elements.length := by
  have changed : ((forestListing vertices).elements.map (fun forest =>
      if ¬ FocusHasTwoRoots forest then finiteCardinality ⟨forestDirectListing vertices forest⟩ else 0)).sum =
      ((forestListing vertices).elements.map (fun forest =>
        if FocusHasOneRoot forest then finiteCardinality ⟨forestDirectListing vertices forest⟩ else 0)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro forest _
    by_cases one : FocusHasOneRoot forest
    · have notTwo := (nonempty_focus_one_or_two vertices nonempty forest).mp one
      simp only [if_pos one, if_pos notTwo]
    · have notNotTwo : ¬ ¬ FocusHasTwoRoots forest :=
        fun notTwo => one ((nonempty_focus_one_or_two vertices nonempty forest).mpr notTwo)
      simp only [if_neg one, if_neg notNotTwo]
  refine changed.trans ?_
  have subtypeSum := weighted_subtype_sum (forestListing vertices) FocusHasOneRoot
    (fun forest => finiteCardinality ⟨forestDirectListing vertices forest⟩)
  exact subtypeSum.symm.trans (one_root_focus_weighted_count vertices)

end ReducibleFlow.Formal

