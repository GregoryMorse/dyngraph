module
public import FixedRootBlockKernel
public import AnchorMassVectorAssembly

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem anchor_fixed_root_kernel {anchor : V} (vertices : FiniteListing V)
    (data : UnrootedAnchorPartitionData V anchor) (mass : V → Nat) (t : Nat) :
    fixedRootMassKernel
      (partitionBlockListing vertices (joinUnrootedAnchorPartition data) (Quotient.mk _ anchor))
      (fun v => mass v.val) ⟨anchor, rfl⟩ t =
      fixedRootMassKernel (subtypeListing vertices data.fst.val) (fun v => mass v.val)
        ⟨anchor, data.fst.property⟩ t :=
  fixed_root_mass_kernel_relabel
    (partitionBlockListing vertices (joinUnrootedAnchorPartition data) (Quotient.mk _ anchor))
    (subtypeListing vertices data.fst.val) (anchorBlockFiberLabels data)
    (fun v => mass v.val) (fun v => mass v.val) (fun _ => rfl) ⟨anchor, rfl⟩ t

theorem anchor_complement_fixed_root_kernel {anchor : V} (vertices : FiniteListing V)
    (data : UnrootedAnchorPartitionData V anchor) (mass : V → Nat)
    (root : AnchorSetoidComplement data.fst) (t : Nat) :
    fixedRootMassKernel
      (partitionBlockListing (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd
        (Quotient.mk data.snd root))
      (fun v => mass v.val.val) ⟨root, rfl⟩ t =
      fixedRootMassKernel
        (partitionBlockListing vertices (joinUnrootedAnchorPartition data)
          (anchorComplementQuotient data (Quotient.mk data.snd root)))
        (fun v => mass v.val) ⟨root.val, rfl⟩ t :=
  fixed_root_mass_kernel_relabel
    (partitionBlockListing (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd
      (Quotient.mk data.snd root))
    (partitionBlockListing vertices (joinUnrootedAnchorPartition data)
      (anchorComplementQuotient data (Quotient.mk data.snd root)))
    (anchorComplementFiberLabels data (Quotient.mk data.snd root))
    (fun v => mass v.val.val) (fun v => mass v.val) (fun _ => rfl) ⟨root, rfl⟩ t

theorem anchor_complement_quotient_not_anchor {anchor : V}
    (data : UnrootedAnchorPartitionData V anchor) (block : Quotient data.snd) :
    anchorComplementQuotient data block ≠ Quotient.mk (joinUnrootedAnchorPartition data) anchor := by
  intro same
  have tags := congrArg (anchorQuotientForward data) same
  have right := anchor_quotient_forward_backward data (Sum.inr block)
  have left := anchor_quotient_forward_backward data (Sum.inl ())
  change anchorQuotientForward data (anchorComplementQuotient data block) = Sum.inr block at right
  change anchorQuotientForward data (Quotient.mk _ anchor) = Sum.inl () at left
  have impossible : Sum.inr (α := Unit) block = Sum.inl () := right.symm.trans (tags.trans left)
  cases impossible

noncomputable def anchorOrdinaryQuotientForward {anchor : V}
    (data : UnrootedAnchorPartitionData V anchor)
    (block : RootComplement (Quotient.mk (joinUnrootedAnchorPartition data) anchor)) : Quotient data.snd :=
  match tag : anchorQuotientForward data block.val with
  | .inl value => by
    cases value
    exact False.elim (block.property (anchor_quotient_of_left_tag data block.val tag))
  | .inr rest => rest

theorem anchor_ordinary_quotient_forward_tag {anchor : V}
    (data : UnrootedAnchorPartitionData V anchor)
    (block : RootComplement (Quotient.mk (joinUnrootedAnchorPartition data) anchor)) :
    anchorQuotientForward data block.val = Sum.inr (anchorOrdinaryQuotientForward data block) := by
  unfold anchorOrdinaryQuotientForward
  split
  next value tag =>
    cases value
    exact False.elim (block.property (anchor_quotient_of_left_tag data block.val tag))
  next rest tag => exact tag

noncomputable def anchorOrdinaryQuotientLabels {anchor : V}
    (data : UnrootedAnchorPartitionData V anchor) :
    LabelIso (RootComplement (Quotient.mk (joinUnrootedAnchorPartition data) anchor)) (Quotient data.snd) where
  forward := anchorOrdinaryQuotientForward data
  backward block := ⟨anchorComplementQuotient data block, anchor_complement_quotient_not_anchor data block⟩
  left_inverse block := Subtype.ext
    (anchor_quotient_of_right_tag data block.val (anchorOrdinaryQuotientForward data block)
      (anchor_ordinary_quotient_forward_tag data block)).symm
  right_inverse block := by
    have first := anchor_ordinary_quotient_forward_tag data
      ⟨anchorComplementQuotient data block, anchor_complement_quotient_not_anchor data block⟩
    have second := anchor_quotient_forward_backward data (Sum.inr block)
    change anchorQuotientForward data (anchorComplementQuotient data block) = Sum.inr block at second
    exact Sum.inr.inj (first.symm.trans second)

theorem anchor_assigned_ordinary_mass_state {anchor : V} (vertices : FiniteListing V)
    (data : UnrootedAnchorPartitionData V anchor) (t : Nat) (suffix : Quotient data.snd → Nat) :
    sortedMassList
      ((subtypeListing (quotientListing vertices (joinUnrootedAnchorPartition data))
        (fun block => block ≠ Quotient.mk _ anchor)).elements.map
          (fun block => anchorAssignedMasses data t suffix block.val)) =
      partitionAssignedMassState (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd suffix := by
  let source := subtypeListing (quotientListing vertices (joinUnrootedAnchorPartition data))
    (fun block => block ≠ Quotient.mk _ anchor)
  let target := quotientListing (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd
  have perm := (label_iso_listing_permutation source target (anchorOrdinaryQuotientLabels data)).map suffix
  rw [List.map_map] at perm
  have values : source.elements.map (fun block => suffix (anchorOrdinaryQuotientForward data block)) =
      source.elements.map (fun block => anchorAssignedMasses data t suffix block.val) := by
    apply List.map_congr_left
    intro block _
    unfold anchorAssignedMasses
    rw [anchor_ordinary_quotient_forward_tag data block]
  rw [show (suffix ∘ (anchorOrdinaryQuotientLabels data).forward) =
      (fun block => suffix (anchorOrdinaryQuotientForward data block)) from rfl, values] at perm
  exact sorted_mass_permutation_equal perm

end ReducibleFlow.Formal

