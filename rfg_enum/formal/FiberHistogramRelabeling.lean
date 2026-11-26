module
public import AnchoredCycleMultiplicityGrouping
public import SubsetRelabeling
public import SingleProtectedAssemblyTransport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {I : Type u} {C : Type w}

def tagFiberCoordinates (tag : I → C) : LabelIso I (Sigma (TagFiber tag)) where
  forward := fun i => ⟨tag i, ⟨i, rfl⟩⟩
  backward := fun i => i.snd.val
  left_inverse := fun _ => rfl
  right_inverse := by
    rintro ⟨c, i, same⟩
    cases same
    rfl

def fiberwiseLabelIso {A : C → Type u} {B : C → Type z}
    (labels : ∀ c, LabelIso (A c) (B c)) : LabelIso (Sigma A) (Sigma B) where
  forward := fun i => ⟨i.fst, (labels i.fst).forward i.snd⟩
  backward := fun i => ⟨i.fst, (labels i.fst).backward i.snd⟩
  left_inverse := fun ⟨c, i⟩ => congrArg (Sigma.mk c) ((labels c).left_inverse i)
  right_inverse := fun ⟨c, i⟩ => congrArg (Sigma.mk c) ((labels c).right_inverse i)

noncomputable def histogramSubsetLabels (indices : FiniteListing I) (tag : I → C)
    (first second : I → Prop) (same : fiberSelectionVector indices tag first = fiberSelectionVector indices tag second) :
    LabelIso I I :=
  (tagFiberCoordinates tag).trans ((fiberwiseLabelIso (fun c =>
    subsetLabelIso (tagFiberListing indices tag c) (splitFiberPredicate tag first c)
      (splitFiberPredicate tag second c) (congrArg Fin.val (congrFun same c)))).trans (tagFiberCoordinates tag).symm)

theorem histogram_subset_labels_tag (indices : FiniteListing I) (tag : I → C)
    (first second : I → Prop) (same : fiberSelectionVector indices tag first = fiberSelectionVector indices tag second) (i : I) :
    tag ((histogramSubsetLabels indices tag first second same).forward i) = tag i :=
  ((subsetLabelIso (tagFiberListing indices tag (tag i)) (splitFiberPredicate tag first (tag i))
    (splitFiberPredicate tag second (tag i)) (congrArg Fin.val (congrFun same (tag i)))).forward ⟨i, rfl⟩).property

theorem histogram_subset_labels_selected (indices : FiniteListing I) (tag : I → C)
    (first second : I → Prop) (same : fiberSelectionVector indices tag first = fiberSelectionVector indices tag second) (i : I) :
    second ((histogramSubsetLabels indices tag first second same).forward i) ↔ first i :=
  subset_label_iso_selected (tagFiberListing indices tag (tag i)) (splitFiberPredicate tag first (tag i))
    (splitFiberPredicate tag second (tag i)) (congrArg Fin.val (congrFun same (tag i))) ⟨i, rfl⟩

noncomputable def extendRootFixedLabels (anchor : I) (labels : LabelIso (RootComplement anchor) (RootComplement anchor)) :
    LabelIso I I := (splitRootLabels anchor).trans ((protectedOptionLabels labels).trans (splitRootLabels anchor).symm)

theorem extend_root_fixed_labels_anchor (anchor : I) (labels : LabelIso (RootComplement anchor) (RootComplement anchor)) :
    (extendRootFixedLabels anchor labels).forward anchor = anchor := by
  change splitRootBackward anchor (Option.map labels.forward ((splitRootLabels anchor).forward anchor)) = anchor
  rw [split_root_at_mark]
  rfl

theorem extend_root_fixed_labels_other (anchor : I) (labels : LabelIso (RootComplement anchor) (RootComplement anchor))
    (i : RootComplement anchor) : (extendRootFixedLabels anchor labels).forward i.val = (labels.forward i).val := by
  change splitRootBackward anchor (Option.map labels.forward ((splitRootLabels anchor).forward i.val)) = _
  rw [split_root_away_from_mark i.property]
  rfl

/-- Equal anchored histograms give an anchor-fixed permutation, built
separately in every tag fiber. No graph or counting identity is assumed. -/
noncomputable def anchoredHistogramLabels (indices : FiniteListing I) (anchor : I) (tag : I → C)
    (first second : UnrootedAnchorBlock I anchor)
    (same : AnchoredCycleHistogram indices anchor tag first = AnchoredCycleHistogram indices anchor tag second) :
    LabelIso I I := extendRootFixedLabels anchor
      (histogramSubsetLabels (remainingCycleListing indices anchor) (fun i => tag i.val)
        (rootAnchorRestriction first) (rootAnchorRestriction second) same)

theorem anchored_histogram_labels_anchor (indices : FiniteListing I) (anchor : I) (tag : I → C)
    (first second : UnrootedAnchorBlock I anchor)
    (same : AnchoredCycleHistogram indices anchor tag first = AnchoredCycleHistogram indices anchor tag second) :
    (anchoredHistogramLabels indices anchor tag first second same).forward anchor = anchor :=
  extend_root_fixed_labels_anchor anchor _

theorem anchored_histogram_labels_tag (indices : FiniteListing I) (anchor : I) (tag : I → C)
    (first second : UnrootedAnchorBlock I anchor)
    (same : AnchoredCycleHistogram indices anchor tag first = AnchoredCycleHistogram indices anchor tag second) (i : I) :
    tag ((anchoredHistogramLabels indices anchor tag first second same).forward i) = tag i := by
  classical
  by_cases atAnchor : i = anchor
  · subst i
    rw [anchored_histogram_labels_anchor]
  · change tag ((extendRootFixedLabels anchor _).forward (⟨i, atAnchor⟩ : RootComplement anchor).val) = _
    rw [extend_root_fixed_labels_other]
    exact histogram_subset_labels_tag _ _ _ _ same ⟨i, atAnchor⟩

theorem anchored_histogram_labels_selected (indices : FiniteListing I) (anchor : I) (tag : I → C)
    (first second : UnrootedAnchorBlock I anchor)
    (same : AnchoredCycleHistogram indices anchor tag first = AnchoredCycleHistogram indices anchor tag second) (i : I) :
    second.val ((anchoredHistogramLabels indices anchor tag first second same).forward i) ↔ first.val i := by
  classical
  by_cases atAnchor : i = anchor
  · subst i
    rw [anchored_histogram_labels_anchor]
    exact ⟨fun _ => first.property, fun _ => second.property⟩
  · change second.val ((extendRootFixedLabels anchor _).forward (⟨i, atAnchor⟩ : RootComplement anchor).val) ↔ _
    rw [extend_root_fixed_labels_other]
    exact histogram_subset_labels_selected _ _ _ _ same ⟨i, atAnchor⟩

end ReducibleFlow.Formal

