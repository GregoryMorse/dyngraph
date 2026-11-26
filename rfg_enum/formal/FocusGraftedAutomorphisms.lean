module
public import FocusMarkedShapeCounts
public import FixedRootPermutationRestriction

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def graftRootExtendedLabels (labels : LabelIso V V) : RootFixingLabelIso (Sum.inl () : Sum Unit V) :=
  ⟨{
    forward := fun node => match node with | .inl _ => .inl () | .inr v => .inr (labels.forward v)
    backward := fun node => match node with | .inl _ => .inl () | .inr v => .inr (labels.backward v)
    left_inverse := by
      intro node
      cases node with
      | inl rootUnit => cases rootUnit; rfl
      | inr v => exact congrArg Sum.inr (labels.left_inverse v)
    right_inverse := by
      intro node
      cases node with
      | inl rootUnit => cases rootUnit; rfl
      | inr v => exact congrArg Sum.inr (labels.right_inverse v) }, rfl⟩

theorem graft_root_nonroot_image (labels : RootFixingLabelIso (Sum.inl () : Sum Unit V)) (v : V) :
    ∃ w, labels.val.forward (.inr v) = .inr w := by
  cases value : labels.val.forward (.inr v) with
  | inl rootUnit =>
    cases rootUnit
    have impossible := label_iso_injective labels.val (value.trans labels.property.symm)
    cases impossible
  | inr w => exact ⟨w, rfl⟩

noncomputable def graftRootRestrictedValue (labels : RootFixingLabelIso (Sum.inl () : Sum Unit V)) (v : V) : V :=
  Classical.choose (graft_root_nonroot_image labels v)

theorem graft_root_restricted_value_spec (labels : RootFixingLabelIso (Sum.inl () : Sum Unit V)) (v : V) :
    labels.val.forward (.inr v) = .inr (graftRootRestrictedValue labels v) :=
  Classical.choose_spec (graft_root_nonroot_image labels v)

def graftRootInverseLabels (labels : RootFixingLabelIso (Sum.inl () : Sum Unit V)) :
    RootFixingLabelIso (Sum.inl () : Sum Unit V) :=
  ⟨labels.val.symm, label_iso_backward_root labels.val labels.property⟩

noncomputable def graftRootRestrictedLabels (labels : RootFixingLabelIso (Sum.inl () : Sum Unit V)) : LabelIso V V where
  forward := graftRootRestrictedValue labels
  backward := graftRootRestrictedValue (graftRootInverseLabels labels)
  left_inverse := by
    intro v
    have restored := congrArg labels.val.backward (graft_root_restricted_value_spec labels v)
    have back := graft_root_restricted_value_spec (graftRootInverseLabels labels) (graftRootRestrictedValue labels v)
    change labels.val.backward (.inr (graftRootRestrictedValue labels v)) =
      .inr (graftRootRestrictedValue (graftRootInverseLabels labels) (graftRootRestrictedValue labels v)) at back
    rw [labels.val.left_inverse, back] at restored
    exact (Sum.inr.inj restored).symm
  right_inverse := by
    intro v
    have restored := congrArg labels.val.forward (graft_root_restricted_value_spec (graftRootInverseLabels labels) v)
    change labels.val.forward (labels.val.backward (.inr v)) =
      labels.val.forward (.inr (graftRootRestrictedValue (graftRootInverseLabels labels) v)) at restored
    rw [labels.val.right_inverse, graft_root_restricted_value_spec labels] at restored
    exact (Sum.inr.inj restored).symm

noncomputable def graftRootPermutationLabels (V : Type u) :
    LabelIso (LabelIso V V) (RootFixingLabelIso (Sum.inl () : Sum Unit V)) where
  forward := graftRootExtendedLabels
  backward := graftRootRestrictedLabels
  left_inverse := by
    intro labels
    apply label_iso_ext
    intro v
    exact (Sum.inr.inj (graft_root_restricted_value_spec (graftRootExtendedLabels labels) v)).symm
  right_inverse := by
    intro labels
    apply Subtype.ext
    apply label_iso_ext
    intro node
    cases node with
    | inl rootUnit => cases rootUnit; exact labels.property.symm
    | inr v => exact (graft_root_restricted_value_spec labels v).symm

def focusRootValue : Option V → Sum Unit V
  | none => .inl ()
  | some v => .inr v

theorem focus_root_value_injective : Function.Injective (focusRootValue (V := V)) := by
  intro first second same
  cases first <;> cases second
  · rfl
  · cases same
  · cases same
  · exact congrArg some (Sum.inr.inj same)

theorem focus_graft_parent_encoded (forest : RootedFocusForest V) (v : V) :
    focusGraftParent forest (.inr v) = focusRootValue (forest.val v) := rfl

theorem graft_extended_parent_encoded (forest : RootedFocusForest V) (labels : LabelIso V V) (v : V) :
    (graftRootExtendedLabels labels).val.forward (focusGraftParent forest (.inr v)) =
      focusRootValue (Option.map labels.forward (forest.val v)) := by
  cases value : forest.val v <;> simp [graftRootExtendedLabels, focusGraftParent, focusRootValue, value]

def GraftedTreeParentAutomorphism (vertices : FiniteListing V) (forest : RootedFocusForest V)
    (labels : RootFixingLabelIso (Sum.inl () : Sum Unit V)) : Prop :=
  ∀ node, labels.val.forward ((focusTreeGraft vertices forest).parent node) =
    (focusTreeGraft vertices forest).parent (labels.val.forward node)

theorem grafted_tree_automorphism_iff (vertices : FiniteListing V) (forest : RootedFocusForest V)
    (labels : LabelIso V V) :
    GraftedTreeParentAutomorphism vertices forest (graftRootExtendedLabels labels) ↔
      FocusForestAutomorphism forest labels := by
  constructor
  · intro preserves v
    have encoded := preserves (.inr v)
    change (graftRootExtendedLabels labels).val.forward (focusGraftParent forest (.inr v)) =
      focusGraftParent forest (.inr (labels.forward v)) at encoded
    rw [graft_extended_parent_encoded, focus_graft_parent_encoded] at encoded
    exact focus_root_value_injective encoded
  · intro preserves node
    cases node with
    | inl rootUnit => cases rootUnit; rfl
    | inr v =>
      change (graftRootExtendedLabels labels).val.forward (focusGraftParent forest (.inr v)) =
        focusGraftParent forest (.inr (labels.forward v))
      rw [graft_extended_parent_encoded, focus_graft_parent_encoded, preserves v]

abbrev GraftedTreeAutomorphismFamily (vertices : FiniteListing V) (forest : RootedFocusForest V) :=
  {labels : RootFixingLabelIso (Sum.inl () : Sum Unit V) // GraftedTreeParentAutomorphism vertices forest labels}

noncomputable def graftedTreeAutomorphismListing (vertices : FiniteListing V) (forest : RootedFocusForest V) :
    FiniteListing (GraftedTreeAutomorphismFamily vertices forest) :=
  subtypeListing (rootFixingLabelIsoListing (sumListing unitListing vertices) (.inl ()))
    (GraftedTreeParentAutomorphism vertices forest)

noncomputable def focusGraftedAutomorphismLabels (vertices : FiniteListing V) (forest : RootedFocusForest V) :
    LabelIso (ColoredSubgroupMember (focusForestAutomorphismSubgroup forest))
      (GraftedTreeAutomorphismFamily vertices forest) :=
  markedSubtypeLabels (graftRootPermutationLabels V) (FocusForestAutomorphism forest)
    (GraftedTreeParentAutomorphism vertices forest) (grafted_tree_automorphism_iff vertices forest)

theorem focus_grafted_automorphism_count (vertices : FiniteListing V) (forest : RootedFocusForest V) :
    (coloredSubgroupListing vertices (focusChartTag forest) (focusForestAutomorphismSubgroup forest)).elements.length =
      (graftedTreeAutomorphismListing vertices forest).elements.length := by
  let labels := focusGraftedAutomorphismLabels vertices forest
  exact bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

/-- The displayed four-factorial quotient has the actual rooted-tree
automorphism count in its denominator and counts actual labeled focus maps. -/
theorem focus_marked_shape_rooted_tree_formula {W : Type u}
    (source : FiniteListing V) (target : FiniteListing W) (shape : RootedFocusForest V)
    (targetTag : W → Bool × Bool)
    (same : ∀ i, (tagFiberListing source (focusChartTag shape) i).elements.length =
      (tagFiberListing target targetTag i).elements.length) :
    (focusMarkedShapeListing target shape targetTag).elements.length =
      (focusChartClassListing.elements.map (fun i => Factorial
        (tagFiberListing source (focusChartTag shape) i).elements.length)).prod /
          (graftedTreeAutomorphismListing source shape).elements.length := by
  rw [focus_marked_shape_factorial_formula_equal_classes source target shape targetTag same,
    focus_grafted_automorphism_count source shape]

end ReducibleFlow.Formal

