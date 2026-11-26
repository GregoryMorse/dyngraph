module
public import SubsetCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def restrictedLabelIso (iso : LabelIso V W) (P : V → Prop) (Q : W → Prop)
    (compatible : ∀ v, P v ↔ Q (iso.forward v)) : LabelIso {v // P v} {w // Q w} where
  forward := fun v => ⟨iso.forward v.val, (compatible v.val).mp v.property⟩
  backward := fun w => ⟨iso.backward w.val,
    (compatible (iso.backward w.val)).mpr ((iso.right_inverse w.val).symm ▸ w.property)⟩
  left_inverse := fun v => Subtype.ext (iso.left_inverse v.val)
  right_inverse := fun w => Subtype.ext (iso.right_inverse w.val)

abbrev AnchorFreeLabel (V : Type u) (h a : V) := {v : V // ¬ (v = h ∨ v = a)}

noncomputable def anchorFreeListing (listing : FiniteListing V) (h a : V) :
    FiniteListing (AnchorFreeLabel V h a) := allowedLoopListing listing (fun v => v = h ∨ v = a)

def anchorRestriction {h a : V} (block : AnchoredBlock V h a) : AnchorFreeLabel V h a → Prop :=
  fun v => block.val v.val

def anchorExtension {h a : V} (different : a ≠ h) (selected : AnchorFreeLabel V h a → Prop) :
    AnchoredBlock V h a :=
  ⟨fun v => v = a ∨ ∃ u : AnchorFreeLabel V h a, u.val = v ∧ selected u,
    ⟨fun atRoot => by
      rcases atRoot with same | ⟨u, same, _⟩
      · exact different same.symm
      · exact u.property (Or.inl same), Or.inl rfl⟩⟩

theorem anchor_extension_restriction {h a : V} (different : a ≠ h) (block : AnchoredBlock V h a) :
    anchorExtension different (anchorRestriction block) = block := by
  apply Subtype.ext
  funext v
  apply propext
  constructor
  · intro expanded
    rcases expanded with same | ⟨u, same, selected⟩
    · exact same.symm ▸ block.property.2
    · exact same ▸ selected
  · intro selected
    classical
    by_cases same : v = a
    · exact Or.inl same
    · refine Or.inr ⟨⟨v, ?_⟩, rfl, selected⟩
      intro excluded
      rcases excluded with rootEq | anchorEq
      · exact block.property.1 (rootEq ▸ selected)
      · exact same anchorEq

theorem anchor_restriction_extension {h a : V} (different : a ≠ h)
    (selected : AnchorFreeLabel V h a → Prop) :
    anchorRestriction (anchorExtension different selected) = selected := by
  funext v
  apply propext
  constructor
  · intro expanded
    rcases expanded with same | ⟨u, same, selected⟩
    · exact False.elim (v.property (Or.inr same))
    · have labels : u = v := Subtype.ext same
      exact labels ▸ selected
  · intro selected
    exact Or.inr ⟨v, rfl, selected⟩

def anchoredSubsetLabels {h a : V} (different : a ≠ h) :
    LabelIso (AnchoredBlock V h a) (AnchorFreeLabel V h a → Prop) where
  forward := anchorRestriction
  backward := anchorExtension different
  left_inverse := anchor_extension_restriction different
  right_inverse := anchor_restriction_extension different

noncomputable def selectedAnchorToSum {h a : V} (block : AnchoredBlock V h a) (v : BlockLabel block) :
    Sum Unit {u : AnchorFreeLabel V h a // anchorRestriction block u} := by
  classical
  exact if same : v.val = a then .inl () else
    .inr ⟨⟨v.val, fun excluded => by
      rcases excluded with rootEq | anchorEq
      · exact block.property.1 ((congrArg block.val rootEq).mp v.property)
      · exact same anchorEq⟩, v.property⟩

def sumToSelectedAnchor {h a : V} (block : AnchoredBlock V h a) :
    Sum Unit {u : AnchorFreeLabel V h a // anchorRestriction block u} → BlockLabel block
  | .inl _ => ⟨a, block.property.2⟩
  | .inr u => ⟨u.val.val, u.property⟩

theorem selected_anchor_sum_selected {h a : V} (block : AnchoredBlock V h a) (v : BlockLabel block) :
    sumToSelectedAnchor block (selectedAnchorToSum block v) = v := by
  classical
  unfold selectedAnchorToSum
  split
  · apply Subtype.ext
    exact (by assumption : v.val = a).symm
  · apply Subtype.ext
    rfl

theorem sum_selected_anchor_sum {h a : V} (block : AnchoredBlock V h a)
    (value : Sum Unit {u : AnchorFreeLabel V h a // anchorRestriction block u}) :
    selectedAnchorToSum block (sumToSelectedAnchor block value) = value := by
  classical
  cases value with
  | inl value =>
    cases value
    change selectedAnchorToSum block ⟨a, block.property.2⟩ = Sum.inl ()
    unfold selectedAnchorToSum
    split
    · rfl
    · rename_i different
      exact False.elim (different rfl)
  | inr u =>
    change selectedAnchorToSum block ⟨u.val.val, u.property⟩ = Sum.inr u
    unfold selectedAnchorToSum
    split
    · rename_i same
      exact False.elim (u.val.property (Or.inr same))
    · apply congrArg Sum.inr
      exact Subtype.ext (Subtype.ext rfl)

theorem anchored_block_selection_size {h a : V} (listing : FiniteListing V) (block : AnchoredBlock V h a) :
    (blockListing listing block).elements.length =
      1 + selectionSize (anchorFreeListing listing h a).elements (anchorRestriction block) := by
  let freeSelected := subtypeListing (anchorFreeListing listing h a) (anchorRestriction block)
  have count := cardinality_bijection ⟨blockListing listing block⟩ ⟨sumListing unitListing freeSelected⟩
    (selectedAnchorToSum block) (sumToSelectedAnchor block)
    (selected_anchor_sum_selected block) (sum_selected_anchor_sum block)
  rw [cardinality_sum ⟨unitListing⟩ ⟨freeSelected⟩ _,
    cardinality_from_listing _ (blockListing listing block), cardinality_from_listing _ unitListing,
    cardinality_from_listing _ freeSelected] at count
  exact count.trans (congrArg (1 + ·) (selection_size_listing (anchorFreeListing listing h a) (anchorRestriction block)))

noncomputable def anchoredBlockSizeListing (listing : FiniteListing V) (h a : V) (m : Nat) :
    FiniteListing {block : AnchoredBlock V h a // (blockListing listing block).elements.length = m} :=
  subtypeListing (anchoredBlockListing listing h a) _

theorem anchored_subset_size_count (listing : FiniteListing V) (h a : V) (different : a ≠ h) (m : Nat) :
    finiteCardinality ⟨anchoredBlockSizeListing listing h a (m + 1)⟩ =
      Binomial (listing.elements.length - 2) m := by
  let labels := restrictedLabelIso (anchoredSubsetLabels different)
    (fun block => (blockListing listing block).elements.length = m + 1)
    (fun selected => selectionSize (anchorFreeListing listing h a).elements selected = m) (by
      intro block
      have size := anchored_block_selection_size listing block
      change _ ↔ selectionSize (anchorFreeListing listing h a).elements (anchorRestriction block) = m
      omega)
  rw [cardinality_bijection _ ⟨subsetSizeListing (anchorFreeListing listing h a) m⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse,
    finite_subset_size_count]
  exact congrArg (fun size => Binomial size m) (allowed_two_length listing h a (Ne.symm different))

theorem anchored_block_size_positive {h a : V} (listing : FiniteListing V) (block : AnchoredBlock V h a) :
    0 < (blockListing listing block).elements.length :=
  finite_listing_positive (blockListing listing block) ⟨a, block.property.2⟩

theorem anchored_block_size_bounded {h a : V} (listing : FiniteListing V) (block : AnchoredBlock V h a) :
    (blockListing listing block).elements.length ≤ listing.elements.length - 1 := by
  have bound := cardinality_injection ⟨blockListing listing block⟩
    ⟨allowedLoopListing listing (fun v => v = h)⟩
    (fun v => ⟨v.val, fun same => block.property.1 ((congrArg block.val same).mp v.property)⟩)
    (fun _ _ same => Subtype.ext (congrArg (fun v : {v : V // ¬v = h} => v.val) same))
  rw [cardinality_from_listing _ (blockListing listing block),
    cardinality_from_listing _ (allowedLoopListing listing (fun v => v = h)), allowed_one_length] at bound
  exact bound

theorem anchored_block_complement_size {h a : V} (listing : FiniteListing V) (block : AnchoredBlock V h a) :
    (complementListing listing block).elements.length =
      listing.elements.length - (blockListing listing block).elements.length := by
  have split := subset_and_complement_size listing block.val
  change (blockListing listing block).elements.length + (complementListing listing block).elements.length =
    listing.elements.length at split
  omega

end ReducibleFlow.Formal

