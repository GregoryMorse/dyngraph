module
public import EquivariantRootedBlockNumericFormula
public import InvariantPredicateRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def rootedBlockNonrootSelection (permutation : LabelIso V V) {h : V}
    (fixed : permutation.forward h = h) (block : EquivariantRootedBlock permutation h) :
    InvariantPredicate (fixedRootComplementPermutation permutation h fixed) :=
  ⟨fun v => block.val.val v.val, fun v => block.property v.val⟩

def rootedBlockFromNonrootSelection (permutation : LabelIso V V) (h : V)
    (fixed : permutation.forward h = h)
    (selected : InvariantPredicate (fixedRootComplementPermutation permutation h fixed)) :
    EquivariantRootedBlock permutation h :=
  ⟨⟨fun v => v = h ∨ ∃ different : v ≠ h, selected.val ⟨v, different⟩, Or.inl rfl⟩, by
    intro v
    constructor
    · rintro (same | ⟨different, chosen⟩)
      · exact Or.inl ((congrArg permutation.forward same).trans fixed)
      · have nextDifferent : permutation.forward v ≠ h :=
          fun same => different (label_iso_injective permutation (same.trans fixed.symm))
        exact Or.inr ⟨nextDifferent, (selected.property ⟨v, different⟩).mp chosen⟩
    · rintro (same | ⟨different, chosen⟩)
      · exact Or.inl (label_iso_injective permutation (same.trans fixed.symm))
      · have oldDifferent : v ≠ h := fun same => different ((congrArg permutation.forward same).trans fixed)
        exact Or.inr ⟨oldDifferent, (selected.property ⟨v, oldDifferent⟩).mpr chosen⟩⟩

theorem rooted_block_nonroot_join_split (permutation : LabelIso V V) {h : V}
    (fixed : permutation.forward h = h) (block : EquivariantRootedBlock permutation h) :
    rootedBlockFromNonrootSelection permutation h fixed (rootedBlockNonrootSelection permutation fixed block) = block := by
  apply Subtype.ext
  apply Subtype.ext
  funext v
  apply propext
  constructor
  · rintro (same | ⟨_, chosen⟩)
    · exact same ▸ block.val.property
    · exact chosen
  · intro chosen
    by_cases same : v = h
    · exact Or.inl same
    · exact Or.inr ⟨same, chosen⟩

theorem rooted_block_nonroot_split_join (permutation : LabelIso V V) {h : V}
    (fixed : permutation.forward h = h)
    (selected : InvariantPredicate (fixedRootComplementPermutation permutation h fixed)) :
    rootedBlockNonrootSelection permutation fixed (rootedBlockFromNonrootSelection permutation h fixed selected) = selected := by
  apply Subtype.ext
  funext v
  apply propext
  constructor
  · rintro (same | ⟨_, chosen⟩)
    · exact False.elim (v.property same)
    · exact chosen
  · intro chosen
    exact Or.inr ⟨v.property, chosen⟩

def rootedBlockNonrootSelectionLabels (permutation : LabelIso V V) (h : V)
    (fixed : permutation.forward h = h) :
    LabelIso (EquivariantRootedBlock permutation h)
      (InvariantPredicate (fixedRootComplementPermutation permutation h fixed)) :=
  ⟨rootedBlockNonrootSelection permutation fixed, rootedBlockFromNonrootSelection permutation h fixed,
    rooted_block_nonroot_join_split permutation fixed, rooted_block_nonroot_split_join permutation fixed⟩

def rootedBlockNonrootFiberLabels (permutation : LabelIso V V) {h : V}
    (fixed : permutation.forward h = h) (block : EquivariantRootedBlock permutation h) :
    LabelIso (RootComplement (⟨h, block.val.property⟩ : {v // block.val.val v}))
      {v : RootComplement h // (rootedBlockNonrootSelection permutation fixed block).val v} where
  forward v := ⟨⟨v.val.val, fun same => v.property (Subtype.ext same)⟩, v.val.property⟩
  backward v := ⟨⟨v.val.val, v.property⟩, fun same => v.val.property (congrArg Subtype.val same)⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

def rootedBlockOutsideFiberLabels (permutation : LabelIso V V) {h : V}
    (fixed : permutation.forward h = h) (block : EquivariantRootedBlock permutation h) :
    LabelIso (AnchorSetoidComplement block.val)
      {v : RootComplement h // ¬ (rootedBlockNonrootSelection permutation fixed block).val v} where
  forward v := ⟨⟨v.val, fun same => v.property (same.symm ▸ block.val.property)⟩, v.property⟩
  backward v := ⟨v.val.val, v.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

theorem rooted_block_inner_profile {X : Type} (vertices : FiniteListing X)
    (permutation : LabelIso X X) {h : X} (fixed : permutation.forward h = h)
    (block : EquivariantRootedBlock permutation h) :
    (numericCycleProfileRemoveUnit (rootedBlockPoolProfile vertices permutation block)).multiplicity =
      (actualMarkedNumericProfile (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)
        (rootedBlockNonrootSelection permutation fixed block)).multiplicity := by
  let pools := subtypeListing vertices block.val.val
  let poolPermutation := rootedBlockPoolPermutation permutation block
  let root : {v // block.val.val v} := ⟨h, block.val.property⟩
  have removed := numeric_unit_cycle_removal_complement_profile pools poolPermutation
    (rootedBlockPoolProfile vertices permutation block) rfl root (Subtype.ext fixed)
  have relabeled := permutation_orbit_inventory_relabel
    (subtypeListing pools (fun v => v ≠ root))
    (subtypeListing (subtypeListing vertices (fun v => v ≠ h))
      (rootedBlockNonrootSelection permutation fixed block).val)
    (rootedBlockNonrootFiberLabels permutation fixed block)
    (fixedRootComplementPermutation poolPermutation root (Subtype.ext fixed))
    (invariantSubsetPermutation (fixedRootComplementPermutation permutation h fixed)
      (rootedBlockNonrootSelection permutation fixed block))
    (fun _ => Subtype.ext (Subtype.ext rfl))
  exact removed.symm.trans relabeled

theorem rooted_block_outside_profile {X : Type} (vertices : FiniteListing X)
    (permutation : LabelIso X X) {h : X} (fixed : permutation.forward h = h)
    (block : EquivariantRootedBlock permutation h) :
    (rootedBlockOutsideProfile vertices permutation block).multiplicity =
      (actualUnmarkedNumericProfile (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)
        (rootedBlockNonrootSelection permutation fixed block)).multiplicity :=
  permutation_orbit_inventory_relabel (subtypeListing vertices (fun v => ¬ block.val.val v))
    (subtypeListing (subtypeListing vertices (fun v => v ≠ h))
      (fun v => ¬ (rootedBlockNonrootSelection permutation fixed block).val v))
    (rootedBlockOutsideFiberLabels permutation fixed block) (rootedBlockComplementPermutation permutation block)
    (invariantSubsetPermutation (fixedRootComplementPermutation permutation h fixed)
      (complementInvariantPredicate (fixedRootComplementPermutation permutation h fixed)
        (rootedBlockNonrootSelection permutation fixed block)))
    (fun _ => Subtype.ext (Subtype.ext rfl))

end ReducibleFlow.Formal

