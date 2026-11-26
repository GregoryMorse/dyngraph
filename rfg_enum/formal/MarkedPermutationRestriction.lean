module
public import GraphInvariantInventoryClasses

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev MarkedFixingLabelIso (marked : V → Prop) :=
  {labels : LabelIso V V // ∀ vertex, marked vertex → labels.forward vertex = vertex}

noncomputable def markedFixingRestrictionLabels (marked : V → Prop) :
    LabelIso (MarkedFixingLabelIso marked)
      (LabelIso {vertex // ¬ marked vertex} {vertex // ¬ marked vertex}) where
  forward labels := markedComplementPermutation labels.val marked labels.property
  backward labels := ⟨extendMarkedComplementLabels marked labels, extended_marked_label_fixed marked labels⟩
  left_inverse := by
    classical
    intro labels
    apply Subtype.ext
    apply label_iso_ext
    intro vertex
    change (if selected : marked vertex then vertex else labels.val.forward vertex) = labels.val.forward vertex
    by_cases selected : marked vertex
    · rw [dif_pos selected]
      exact (labels.property vertex selected).symm
    · rw [dif_neg selected]
  right_inverse := by
    classical
    intro labels
    apply label_iso_ext
    intro vertex
    apply Subtype.ext
    change (if selected : marked vertex.val then vertex.val else (labels.forward ⟨vertex.val, selected⟩).val) =
      (labels.forward vertex).val
    simp only [dif_neg vertex.property]

def rootFixingMarkedLabels (root : V) :
    LabelIso (RootFixingLabelIso root) (MarkedFixingLabelIso (fun vertex => vertex = root)) where
  forward labels := ⟨labels.val, rootFixingMarkedPoints root labels⟩
  backward labels := ⟨labels.val, labels.property root rfl⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

def rootExitFixingMarkedLabels (root exit : V) :
    LabelIso (RootExitFixingLabelIso root exit)
      (MarkedFixingLabelIso (fun vertex => vertex = root ∨ vertex = exit)) where
  forward labels := ⟨labels.val, rootExitFixingMarkedPoints root exit labels⟩
  backward labels := ⟨labels.val, labels.property root (Or.inl rfl), labels.property exit (Or.inr rfl)⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

noncomputable def rootFixingUnmarkedLabels (root : V) :
    LabelIso (RootFixingLabelIso root)
      (LabelIso {vertex : V // ¬ vertex = root} {vertex : V // ¬ vertex = root}) :=
  (rootFixingMarkedLabels root).trans (markedFixingRestrictionLabels (fun vertex => vertex = root))

noncomputable def rootExitFixingUnmarkedLabels (root exit : V) :
    LabelIso (RootExitFixingLabelIso root exit)
      (LabelIso {vertex : V // ¬ (vertex = root ∨ vertex = exit)}
        {vertex : V // ¬ (vertex = root ∨ vertex = exit)}) :=
  (rootExitFixingMarkedLabels root exit).trans
    (markedFixingRestrictionLabels (fun vertex => vertex = root ∨ vertex = exit))

theorem root_fixing_unmarked_inventory (vertices : FiniteListing V) (root : V)
    (labels : RootFixingLabelIso root) :
    PermutationOrbitInventory (markedComplementListing vertices (fun vertex => vertex = root))
        ((rootFixingUnmarkedLabels root).forward labels) =
      rootFixingCycleInventory vertices root labels := rfl

theorem root_exit_fixing_unmarked_inventory (vertices : FiniteListing V) (root exit : V)
    (labels : RootExitFixingLabelIso root exit) :
    PermutationOrbitInventory (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit))
        ((rootExitFixingUnmarkedLabels root exit).forward labels) =
      rootExitFixingCycleInventory vertices root exit labels := rfl

end ReducibleFlow.Formal

