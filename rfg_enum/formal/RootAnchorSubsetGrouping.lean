module
public import RootedHeaderSubsetFormula
public import IntegerSubsetGrouping
public import TerminalRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def rootAnchorRestriction {h : V} (block : UnrootedAnchorBlock V h) : RootComplement h → Prop :=
  fun v => block.val v.val

def rootAnchorExtension (h : V) (selected : RootComplement h → Prop) : UnrootedAnchorBlock V h :=
  ⟨fun v => v = h ∨ ∃ label : RootComplement h, label.val = v ∧ selected label, Or.inl rfl⟩

theorem root_anchor_extension_restriction {h : V} (block : UnrootedAnchorBlock V h) :
    rootAnchorExtension h (rootAnchorRestriction block) = block := by
  apply Subtype.ext
  funext v
  apply propext
  constructor
  · rintro (same | ⟨label, same, member⟩)
    · exact same.symm ▸ block.property
    · exact same ▸ member
  · intro member
    by_cases same : v = h
    · exact Or.inl same
    · exact Or.inr ⟨⟨v, same⟩, rfl, member⟩

theorem root_anchor_restriction_extension (h : V) (selected : RootComplement h → Prop) :
    rootAnchorRestriction (rootAnchorExtension h selected) = selected := by
  funext v
  apply propext
  constructor
  · rintro (same | ⟨label, same, member⟩)
    · exact False.elim (v.property same)
    · exact (Subtype.ext same : label = v) ▸ member
  · intro member
    exact Or.inr ⟨v, rfl, member⟩

def rootAnchorSubsetLabels (h : V) : LabelIso (UnrootedAnchorBlock V h) (RootComplement h → Prop) where
  forward := rootAnchorRestriction
  backward := rootAnchorExtension h
  left_inverse := root_anchor_extension_restriction
  right_inverse := root_anchor_restriction_extension h

noncomputable def rootAnchorSelectedLabels {h : V} (block : UnrootedAnchorBlock V h) :
    LabelIso {v : V // block.val v} (Sum Unit {v : RootComplement h // rootAnchorRestriction block v}) where
  forward v := if same : v.val = h then .inl () else .inr ⟨⟨v.val, same⟩, v.property⟩
  backward tag := match tag with
    | .inl _ => ⟨h, block.property⟩
    | .inr v => ⟨v.val.val, v.property⟩
  left_inverse := by
    intro v
    by_cases same : v.val = h
    · simp only [dif_pos same]
      exact Subtype.ext same.symm
    · simp only [dif_neg same]
  right_inverse := by
    intro tag
    cases tag with
    | inl tag =>
      cases tag
      rw [dif_pos (show (⟨h, block.property⟩ : {v : V // block.val v}).val = h from rfl)]
    | inr v => rw [dif_neg v.val.property]

theorem root_anchor_selected_size (vertices : FiniteListing V) (h : V) (block : UnrootedAnchorBlock V h) :
    (subtypeListing vertices block.val).elements.length =
      1 + selectionSize (subtypeListing vertices (fun v => v ≠ h)).elements (rootAnchorRestriction block) := by
  let rest := subtypeListing (subtypeListing vertices (fun v => v ≠ h)) (rootAnchorRestriction block)
  have size := bijection_listing_length (subtypeListing vertices block.val) (sumListing unitListing rest)
    (rootAnchorSelectedLabels block).forward (rootAnchorSelectedLabels block).backward
    (rootAnchorSelectedLabels block).left_inverse (rootAnchorSelectedLabels block).right_inverse
  simp only [sumListing, unitListing, List.length_append, List.length_map,
    List.length_cons, List.length_nil] at size
  exact size.trans (congrArg (1 + ·) (selection_size_listing _ _))

theorem root_anchor_integer_size_sum (vertices : FiniteListing V) (h : V) (weight : Nat → Int) :
    ((unrootedAnchorBlockListing vertices h).elements.map (fun block =>
      weight (subtypeListing vertices block.val).elements.length)).sum =
        IntPrefixSum vertices.elements.length
          (fun m => (Binomial (vertices.elements.length - 1) m : Int) * weight (m + 1)) := by
  let rest := subtypeListing vertices (fun v => v ≠ h)
  have transported := weighted_sum_relabel_integer (unrootedAnchorBlockListing vertices h)
    (predicateListing rest.elements rest.complete) (rootAnchorSubsetLabels h)
    (fun block => weight (subtypeListing vertices block.val).elements.length)
    (fun selected => weight (selectionSize rest.elements selected + 1)) (by
      intro block
      rw [root_anchor_selected_size]
      exact congrArg weight (Nat.add_comm _ _))
  have elements : (predicateListing rest.elements rest.complete).elements = predicateCandidates rest.elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup rest.nodup)
  rw [elements] at transported
  have grouped := subset_integer_size_sum rest (fun m => weight (m + 1))
  have size : rest.elements.length = vertices.elements.length - 1 := allowed_one_length vertices h
  rw [size] at grouped
  have positive := finite_listing_positive vertices h
  rw [show vertices.elements.length - 1 + 1 = vertices.elements.length by omega] at grouped
  exact transported.trans grouped

end ReducibleFlow.Formal

