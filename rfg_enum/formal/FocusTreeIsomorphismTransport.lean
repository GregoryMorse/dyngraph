module
public import LayerFocusShapeAssemblyIso
public import FocusGraftedAutomorphisms

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v
variable {C : Type u} {D : Type v}

abbrev FocusTreeParentIso (source : FiniteListing C) (target : FiniteListing D)
    (first : RootedFocusForest C) (second : RootedFocusForest D) :=
  RootedParentTreeIso (focusTreeGraft source first) (focusTreeGraft target second)

theorem focus_tree_iso_nonroot_ne_root (source : FiniteListing C) (target : FiniteListing D)
    (first : RootedFocusForest C) (second : RootedFocusForest D)
    (iso : FocusTreeParentIso source target first second) (vertex : C) :
    iso.labels.forward (.inr vertex) ≠ .inl () := by
  intro mapped
  have impossible := label_iso_injective iso.labels (mapped.trans iso.root.symm)
  cases impossible

/-- A root-preserving tree bijection restricts constructively to the
literal nonroot cone labels; the external root cannot be its image. -/
def focusTreeIsoNonrootForward (source : FiniteListing C) (target : FiniteListing D)
    (first : RootedFocusForest C) (second : RootedFocusForest D)
    (iso : FocusTreeParentIso source target first second) (vertex : C) : D :=
  match image : iso.labels.forward (.inr vertex) with
  | .inl root => by
    cases root
    exact False.elim (focus_tree_iso_nonroot_ne_root source target first second iso vertex image)
  | .inr moved => moved

theorem focus_tree_iso_nonroot_image (source : FiniteListing C) (target : FiniteListing D)
    (first : RootedFocusForest C) (second : RootedFocusForest D)
    (iso : FocusTreeParentIso source target first second) (vertex : C) :
    iso.labels.forward (.inr vertex) = .inr (focusTreeIsoNonrootForward source target first second iso vertex) := by
  cases image : iso.labels.forward (.inr vertex) with
  | inl root =>
    cases root
    exact False.elim (focus_tree_iso_nonroot_ne_root source target first second iso vertex image)
  | inr moved =>
    dsimp only [focusTreeIsoNonrootForward, FocusTreeParentIso]
    split <;> simp_all

def focusTreeIsoNonrootLabels (source : FiniteListing C) (target : FiniteListing D)
    (first : RootedFocusForest C) (second : RootedFocusForest D)
    (iso : FocusTreeParentIso source target first second) : LabelIso C D where
  forward := focusTreeIsoNonrootForward source target first second iso
  backward := focusTreeIsoNonrootForward target source second first iso.symm
  left_inverse vertex := by
    apply Sum.inr.inj
    exact (focus_tree_iso_nonroot_image target source second first iso.symm
      (focusTreeIsoNonrootForward source target first second iso vertex)).symm.trans
        ((congrArg iso.labels.backward (focus_tree_iso_nonroot_image source target first second iso vertex).symm).trans
          (iso.labels.left_inverse (.inr vertex)))
  right_inverse vertex := by
    apply Sum.inr.inj
    exact (focus_tree_iso_nonroot_image source target first second iso
      (focusTreeIsoNonrootForward target source second first iso.symm vertex)).symm.trans
        ((congrArg iso.labels.forward (focus_tree_iso_nonroot_image target source second first iso.symm vertex).symm).trans
          (iso.labels.right_inverse (.inr vertex)))

theorem focus_tree_iso_root_value (source : FiniteListing C) (target : FiniteListing D)
    (first : RootedFocusForest C) (second : RootedFocusForest D)
    (iso : FocusTreeParentIso source target first second) (value : Option C) :
    iso.labels.forward (focusRootValue value) =
      focusRootValue (Option.map (focusTreeIsoNonrootLabels source target first second iso).forward value) := by
  cases value with
  | none => exact iso.root
  | some vertex => exact focus_tree_iso_nonroot_image source target first second iso vertex

theorem focus_tree_iso_nonroot_focus (source : FiniteListing C) (target : FiniteListing D)
    (first : RootedFocusForest C) (second : RootedFocusForest D)
    (iso : FocusTreeParentIso source target first second) (vertex : C) :
    Option.map (focusTreeIsoNonrootLabels source target first second iso).forward (first.val vertex) =
      second.val ((focusTreeIsoNonrootLabels source target first second iso).forward vertex) := by
  have carried := iso.parent (.inr vertex)
  rw [focus_tree_iso_nonroot_image source target first second iso vertex] at carried
  have encoded : iso.labels.forward (focusRootValue (first.val vertex)) =
      focusRootValue (second.val ((focusTreeIsoNonrootLabels source target first second iso).forward vertex)) := carried
  rw [focus_tree_iso_root_value] at encoded
  exact focus_root_value_injective encoded

/-- Deleting the fixed external root preserves the complete literal
focus map under the induced cone-label bijection. -/
theorem focus_tree_iso_transport_forest (source : FiniteListing C) (target : FiniteListing D)
    (first : RootedFocusForest C) (second : RootedFocusForest D)
    (iso : FocusTreeParentIso source target first second) :
    transportForest (focusTreeIsoNonrootLabels source target first second iso) first = second := by
  apply Subtype.ext
  funext vertex
  exact (focus_tree_iso_nonroot_focus source target first second iso
    ((focusTreeIsoNonrootLabels source target first second iso).backward vertex)).trans
      (congrArg second.val ((focusTreeIsoNonrootLabels source target first second iso).right_inverse vertex))

def focusTreeIsoOfForestLabels (source : FiniteListing C) (target : FiniteListing D)
    (first : RootedFocusForest C) (second : RootedFocusForest D) (labels : LabelIso C D)
    (carried : transportForest labels first = second) : FocusTreeParentIso source target first second where
  labels := rootedParentTreeSumLabels labels
  root := rfl
  parent vertex := by
    cases vertex with
    | inl root => cases root; rfl
    | inr vertex =>
      have focus : Option.map labels.forward (first.val vertex) = second.val (labels.forward vertex) := by
        have same := congrArg (fun forest => forest.val (labels.forward vertex)) carried
        change Option.map labels.forward (first.val (labels.backward (labels.forward vertex))) = _ at same
        exact (congrArg (fun v => Option.map labels.forward (first.val v)) (labels.left_inverse vertex)).symm.trans same
      change (rootedParentTreeSumLabels labels).forward (focusRootValue (first.val vertex)) =
        focusRootValue (second.val (labels.forward vertex))
      rw [← focus]
      cases first.val vertex <;> rfl

end ReducibleFlow.Formal

