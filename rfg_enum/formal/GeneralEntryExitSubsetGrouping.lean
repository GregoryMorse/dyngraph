module
public import GeneralEntryExitReachableCounts
public import RootAnchorSubsetGrouping

@[expose] public section

/-! The exact two-distinguished-label binomial factor. Both physical
endpoints are selected; all remaining selected labels are freely chosen. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def entryExitSubsetRestriction {h t : V} (different : h ≠ t) (selected : GeneralEntryExitSubset h t) :
    UnrootedAnchorBlock (RootComplement t) ⟨h, different⟩ :=
  ⟨fun v => selected.val v.val, selected.property.1⟩

def entryExitSubsetExtension {h t : V} (different : h ≠ t)
    (block : UnrootedAnchorBlock (RootComplement t) ⟨h, different⟩) : GeneralEntryExitSubset h t :=
  ⟨fun v => v = t ∨ ∃ label : RootComplement t, label.val = v ∧ block.val label,
    Or.inr ⟨⟨h, different⟩, rfl, block.property⟩, Or.inl rfl⟩

theorem entry_exit_subset_extension_restriction {h t : V} (different : h ≠ t)
    (selected : GeneralEntryExitSubset h t) :
    entryExitSubsetExtension different (entryExitSubsetRestriction different selected) = selected := by
  apply Subtype.ext
  funext v
  apply propext
  constructor
  · rintro (same | ⟨label, same, member⟩)
    · exact same.symm ▸ selected.property.2
    · exact same ▸ member
  · intro member
    by_cases same : v = t
    · exact Or.inl same
    · exact Or.inr ⟨⟨v, same⟩, rfl, member⟩

theorem entry_exit_subset_restriction_extension {h t : V} (different : h ≠ t)
    (block : UnrootedAnchorBlock (RootComplement t) ⟨h, different⟩) :
    entryExitSubsetRestriction different (entryExitSubsetExtension different block) = block := by
  apply Subtype.ext
  funext v
  apply propext
  constructor
  · rintro (same | ⟨label, same, member⟩)
    · exact False.elim (v.property same)
    · exact (Subtype.ext same : label = v) ▸ member
  · intro member
    exact Or.inr ⟨v, rfl, member⟩

def entryExitSubsetLabels {h t : V} (different : h ≠ t) :
    LabelIso (GeneralEntryExitSubset h t) (UnrootedAnchorBlock (RootComplement t) ⟨h, different⟩) where
  forward := entryExitSubsetRestriction different
  backward := entryExitSubsetExtension different
  left_inverse := entry_exit_subset_extension_restriction different
  right_inverse := entry_exit_subset_restriction_extension different

noncomputable def entryExitSelectedLabels {h t : V} (different : h ≠ t) (selected : GeneralEntryExitSubset h t) :
    LabelIso {v : V // selected.val v}
      (Sum Unit {v : RootComplement t // (entryExitSubsetRestriction different selected).val v}) where
  forward v := if same : v.val = t then .inl () else .inr ⟨⟨v.val, same⟩, v.property⟩
  backward tag := match tag with
    | .inl _ => ⟨t, selected.property.2⟩
    | .inr v => ⟨v.val.val, v.property⟩
  left_inverse := by
    intro v
    by_cases same : v.val = t
    · simp only [dite_eq_left same]
      exact Subtype.ext same.symm
    · simp only [dite_eq_right same]
  right_inverse := by
    intro tag
    cases tag with
    | inl tag =>
      cases tag
      rw [dite_eq_left (show (⟨t, selected.property.2⟩ : {v : V // selected.val v}).val = t from rfl)]
    | inr v => rw [dite_eq_right v.val.property]

theorem entry_exit_selected_size {h t : V} (vertices : FiniteListing V) (different : h ≠ t)
    (selected : GeneralEntryExitSubset h t) :
    (subtypeListing vertices selected.val).elements.length =
      1 + (subtypeListing (subtypeListing vertices (fun v => v ≠ t))
        (entryExitSubsetRestriction different selected).val).elements.length := by
  let rest := subtypeListing (subtypeListing vertices (fun v => v ≠ t))
    (entryExitSubsetRestriction different selected).val
  have size := bijection_listing_length (subtypeListing vertices selected.val) (sumListing unitListing rest)
    (entryExitSelectedLabels different selected).forward (entryExitSelectedLabels different selected).backward
    (entryExitSelectedLabels different selected).left_inverse (entryExitSelectedLabels different selected).right_inverse
  simpa only [sumListing, unitListing, List.length_append, List.length_map, List.length_cons, List.length_nil] using size

theorem entry_exit_subset_integer_size_sum (vertices : FiniteListing V) (h t : V)
    (different : h ≠ t) (weight : Nat → Int) :
    ((generalEntryExitSubsetListing vertices h t).elements.map (fun selected =>
      weight (subtypeListing vertices selected.val).elements.length)).sum =
      IntPrefixSum (vertices.elements.length - 1) (fun m =>
        (Binomial (vertices.elements.length - 2) m : Int) * weight (m + 2)) := by
  let rest := subtypeListing vertices (fun v => v ≠ t)
  let root : RootComplement t := ⟨h, different⟩
  have transported := weighted_sum_relabel_integer (generalEntryExitSubsetListing vertices h t)
    (unrootedAnchorBlockListing rest root) (entryExitSubsetLabels different)
    (fun selected => weight (subtypeListing vertices selected.val).elements.length)
    (fun block => weight ((subtypeListing rest block.val).elements.length + 1)) (by
      intro selected
      rw [entry_exit_selected_size vertices different selected]
      exact congrArg weight (Nat.add_comm _ _))
  have grouped := root_anchor_integer_size_sum rest root (fun m => weight (m + 1))
  have size : rest.elements.length = vertices.elements.length - 1 := allowed_one_length vertices t
  rw [size, show vertices.elements.length - 1 - 1 = vertices.elements.length - 2 by omega] at grouped
  exact transported.trans grouped

end ReducibleFlow.Formal

