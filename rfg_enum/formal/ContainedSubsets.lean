module
public import SubsetRelabeling

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def subsetRestriction (S P : V → Prop) (v : {v // S v}) : Prop := P v.val

def subsetExtension (S : V → Prop) (Q : {v // S v} → Prop) (v : V) : Prop :=
  ∃ member : S v, Q ⟨v, member⟩

theorem subset_extension_restriction {S P : V → Prop} (contained : ∀ v, P v → S v) :
    subsetExtension S (subsetRestriction S P) = P := by
  funext v
  apply propext
  exact ⟨fun ⟨_, selected⟩ => selected, fun selected => ⟨contained v selected, selected⟩⟩

theorem subset_restriction_extension (S : V → Prop) (Q : {v // S v} → Prop) :
    subsetRestriction S (subsetExtension S Q) = Q := by
  funext v
  apply propext
  exact ⟨fun ⟨_, selected⟩ => selected, fun selected => ⟨v.property, selected⟩⟩

def containedSelectedLabels {S P : V → Prop} (contained : ∀ v, P v → S v) :
    LabelIso {v // P v} {v : {v // S v} // subsetRestriction S P v} where
  forward := fun v => ⟨⟨v.val, contained v.val v.property⟩, v.property⟩
  backward := fun v => ⟨v.val.val, v.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem contained_selection_size (listing : FiniteListing V) {S P : V → Prop}
    (contained : ∀ v, P v → S v) :
    selectionSize (subtypeListing listing S).elements (subsetRestriction S P) =
      selectionSize listing.elements P := by
  have same := bijection_listing_length (subtypeListing listing P)
    (subtypeListing (subtypeListing listing S) (subsetRestriction S P))
    (containedSelectedLabels contained).forward (containedSelectedLabels contained).backward
    (containedSelectedLabels contained).left_inverse (containedSelectedLabels contained).right_inverse
  rw [selection_size_listing, selection_size_listing] at same
  exact same.symm

def ContainedSubset (listing : FiniteListing V) (S : V → Prop) (s : Nat) :=
  {P : V → Prop // (∀ v, P v → S v) ∧ selectionSize listing.elements P = s}

noncomputable def containedSubsetListing (listing : FiniteListing V) (S : V → Prop) (s : Nat) :
    FiniteListing (ContainedSubset listing S s) :=
  subtypeListing (predicateListing listing.elements listing.complete) _

def restrictContainedSubset (listing : FiniteListing V) (S : V → Prop) (s : Nat)
    (selected : ContainedSubset listing S s) :
    {Q : {v // S v} → Prop // selectionSize (subtypeListing listing S).elements Q = s} :=
  ⟨subsetRestriction S selected.val, (contained_selection_size listing selected.property.1).trans selected.property.2⟩

def extendContainedSubset (listing : FiniteListing V) (S : V → Prop) (s : Nat)
    (selected : {Q : {v // S v} → Prop // selectionSize (subtypeListing listing S).elements Q = s}) :
    ContainedSubset listing S s := by
  have contained : ∀ v, subsetExtension S selected.val v → S v := fun _ ⟨member, _⟩ => member
  have size := contained_selection_size listing contained
  rw [subset_restriction_extension] at size
  exact ⟨subsetExtension S selected.val, contained, size.symm.trans selected.property⟩

theorem extend_restrict_contained_subset (listing : FiniteListing V) (S : V → Prop) (s : Nat)
    (selected : ContainedSubset listing S s) :
    extendContainedSubset listing S s (restrictContainedSubset listing S s selected) = selected :=
  Subtype.ext (subset_extension_restriction selected.property.1)

theorem restrict_extend_contained_subset (listing : FiniteListing V) (S : V → Prop) (s : Nat)
    (selected : {Q : {v // S v} → Prop // selectionSize (subtypeListing listing S).elements Q = s}) :
    restrictContainedSubset listing S s (extendContainedSubset listing S s selected) = selected :=
  Subtype.ext (subset_restriction_extension S selected.val)

theorem contained_subset_count (listing : FiniteListing V) (S : V → Prop) (s : Nat) :
    finiteCardinality ⟨containedSubsetListing listing S s⟩ =
      Binomial (selectionSize listing.elements S) s := by
  rw [cardinality_bijection _ ⟨subsetSizeListing (subtypeListing listing S) s⟩
    (restrictContainedSubset listing S s) (extendContainedSubset listing S s)
    (extend_restrict_contained_subset listing S s) (restrict_extend_contained_subset listing S s)]
  rw [finite_subset_size_count, selection_size_listing]

end ReducibleFlow.Formal

