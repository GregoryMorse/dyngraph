module
public import RootAnchorSubsetGrouping
public import SeparatedAnchorPartitions

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def separatedRootRestriction {h exit : V} (different : h ≠ exit)
    (block : SeparatedAnchorBlock V h exit) : UnrootedAnchorBlock (RootComplement exit) ⟨h, different⟩ :=
  ⟨fun v => block.val.val v.val, block.val.property⟩

def separatedRootExtension {h exit : V} (different : h ≠ exit)
    (block : UnrootedAnchorBlock (RootComplement exit) ⟨h, different⟩) : SeparatedAnchorBlock V h exit :=
  ⟨⟨fun v => ∃ label : RootComplement exit, label.val = v ∧ block.val label,
    ⟨⟨h, different⟩, rfl, block.property⟩⟩,
    fun ⟨label, same, _⟩ => label.property same⟩

theorem separated_root_extension_restriction {h exit : V} (different : h ≠ exit)
    (block : SeparatedAnchorBlock V h exit) :
    separatedRootExtension different (separatedRootRestriction different block) = block := by
  apply Subtype.ext
  apply Subtype.ext
  funext v
  apply propext
  constructor
  · intro ⟨label, same, member⟩
    exact same ▸ member
  · intro member
    exact ⟨⟨v, fun same => block.property (same ▸ member)⟩, rfl, member⟩

theorem separated_root_restriction_extension {h exit : V} (different : h ≠ exit)
    (block : UnrootedAnchorBlock (RootComplement exit) ⟨h, different⟩) :
    separatedRootRestriction different (separatedRootExtension different block) = block := by
  apply Subtype.ext
  funext v
  apply propext
  constructor
  · intro ⟨label, same, member⟩
    exact (Subtype.ext same : label = v) ▸ member
  · intro member
    exact ⟨v, rfl, member⟩

def separatedRootSubsetLabels {h exit : V} (different : h ≠ exit) :
    LabelIso (SeparatedAnchorBlock V h exit) (UnrootedAnchorBlock (RootComplement exit) ⟨h, different⟩) where
  forward := separatedRootRestriction different
  backward := separatedRootExtension different
  left_inverse := separated_root_extension_restriction different
  right_inverse := separated_root_restriction_extension different

def separatedRootSelectedLabels {h exit : V} (different : h ≠ exit) (block : SeparatedAnchorBlock V h exit) :
    LabelIso {v : V // block.val.val v}
      {v : RootComplement exit // (separatedRootRestriction different block).val v} where
  forward := fun v => ⟨⟨v.val, fun same => block.property ((congrArg block.val.val same).mp v.property)⟩, v.property⟩
  backward := fun v => ⟨v.val.val, v.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem separated_root_selected_size {h exit : V} (vertices : FiniteListing V)
    (different : h ≠ exit) (block : SeparatedAnchorBlock V h exit) :
    (subtypeListing vertices block.val.val).elements.length =
      (subtypeListing (subtypeListing vertices (fun v => v ≠ exit))
        (separatedRootRestriction different block).val).elements.length :=
  bijection_listing_length _ _ (separatedRootSelectedLabels different block).forward
    (separatedRootSelectedLabels different block).backward (separatedRootSelectedLabels different block).left_inverse
    (separatedRootSelectedLabels different block).right_inverse

theorem separated_root_integer_size_sum (vertices : FiniteListing V) (h exit : V)
    (different : h ≠ exit) (weight : Nat → Int) :
    ((separatedAnchorBlockListing vertices h exit).elements.map (fun block =>
      weight (subtypeListing vertices block.val.val).elements.length)).sum =
      IntPrefixSum (vertices.elements.length - 1)
        (fun m => (Binomial (vertices.elements.length - 2) m : Int) * weight (m + 1)) := by
  let rest := subtypeListing vertices (fun v => v ≠ exit)
  let root : RootComplement exit := ⟨h, different⟩
  have transported := weighted_sum_relabel_integer (separatedAnchorBlockListing vertices h exit)
    (unrootedAnchorBlockListing rest root) (separatedRootSubsetLabels different)
    (fun block => weight (subtypeListing vertices block.val.val).elements.length)
    (fun block => weight (subtypeListing rest block.val).elements.length)
    (fun block => congrArg weight (separated_root_selected_size vertices different block))
  have grouped := root_anchor_integer_size_sum rest root weight
  have size : rest.elements.length = vertices.elements.length - 1 := allowed_one_length vertices exit
  rw [size, show vertices.elements.length - 1 - 1 = vertices.elements.length - 2 by omega] at grouped
  exact transported.trans grouped

end ReducibleFlow.Formal

