module
public import MassKernelRelabeling

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def anchorVertexTag {anchor : V} (data : UnrootedAnchorPartitionData V anchor)
    (v : V) : Sum Unit (Quotient data.snd) :=
  if member : data.fst.val v then .inl () else .inr (Quotient.mk data.snd ⟨v, member⟩)

theorem anchor_vertex_tag_related {anchor : V} (data : UnrootedAnchorPartitionData V anchor)
    {a b : V} (related : (joinUnrootedAnchorPartition data).r a b) :
    anchorVertexTag data a = anchorVertexTag data b := by
  rcases related with both | ⟨absentA, absentB, same⟩
  · unfold anchorVertexTag
    rw [dif_pos both.1, dif_pos both.2]
  · unfold anchorVertexTag
    rw [dif_neg absentA, dif_neg absentB]
    exact congrArg Sum.inr (Quotient.sound same)

noncomputable def anchorQuotientForward {anchor : V} (data : UnrootedAnchorPartitionData V anchor) :
    Quotient (joinUnrootedAnchorPartition data) → Sum Unit (Quotient data.snd) :=
  Quotient.lift (anchorVertexTag data) (fun _ _ same => anchor_vertex_tag_related data same)

def anchorComplementQuotient {anchor : V} (data : UnrootedAnchorPartitionData V anchor) :
    Quotient data.snd → Quotient (joinUnrootedAnchorPartition data) :=
  Quotient.lift (fun v => Quotient.mk _ v.val)
    (fun a b same => Quotient.sound ((joined_complement_class data a b).mpr same))

def anchorQuotientBackward {anchor : V} (data : UnrootedAnchorPartitionData V anchor) :
    Sum Unit (Quotient data.snd) → Quotient (joinUnrootedAnchorPartition data)
  | .inl _ => Quotient.mk _ anchor
  | .inr block => anchorComplementQuotient data block

theorem anchor_quotient_backward_forward {anchor : V} (data : UnrootedAnchorPartitionData V anchor)
    (block : Quotient (joinUnrootedAnchorPartition data)) :
    anchorQuotientBackward data (anchorQuotientForward data block) = block := by
  induction block using Quotient.inductionOn with
  | h v =>
    change anchorQuotientBackward data (anchorVertexTag data v) = Quotient.mk _ v
    unfold anchorVertexTag
    by_cases member : data.fst.val v
    · rw [dif_pos member]
      exact Quotient.sound (Or.inl ⟨data.fst.property, member⟩)
    · rw [dif_neg member]
      rfl

theorem anchor_quotient_forward_backward {anchor : V} (data : UnrootedAnchorPartitionData V anchor)
    (block : Sum Unit (Quotient data.snd)) :
    anchorQuotientForward data (anchorQuotientBackward data block) = block := by
  cases block with
  | inl value =>
    cases value
    change anchorVertexTag data anchor = Sum.inl ()
    unfold anchorVertexTag
    rw [dif_pos data.fst.property]
  | inr block =>
    induction block using Quotient.inductionOn with
    | h v =>
      change anchorVertexTag data v.val = Sum.inr (Quotient.mk data.snd v)
      unfold anchorVertexTag
      rw [dif_neg v.property]

noncomputable def anchorQuotientLabels {anchor : V} (data : UnrootedAnchorPartitionData V anchor) :
    LabelIso (Quotient (joinUnrootedAnchorPartition data)) (Sum Unit (Quotient data.snd)) :=
  ⟨anchorQuotientForward data, anchorQuotientBackward data,
    anchor_quotient_backward_forward data, anchor_quotient_forward_backward data⟩

theorem anchor_quotient_block_count {anchor : V} (vertices : FiniteListing V)
    (data : UnrootedAnchorPartitionData V anchor) :
    (quotientListing vertices (joinUnrootedAnchorPartition data)).elements.length =
      1 + (quotientListing (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd).elements.length := by
  have count := bijection_listing_length (quotientListing vertices (joinUnrootedAnchorPartition data))
    (sumListing unitListing (quotientListing (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd))
    (anchorQuotientLabels data).forward (anchorQuotientLabels data).backward
    (anchorQuotientLabels data).left_inverse (anchorQuotientLabels data).right_inverse
  simpa only [sumListing, List.length_append, List.length_map, unitListing, List.length_cons, List.length_nil] using count

def anchorBlockFiberLabels {anchor : V} (data : UnrootedAnchorPartitionData V anchor) :
    LabelIso (PartitionBlock (joinUnrootedAnchorPartition data) (Quotient.mk _ anchor))
      {v : V // data.fst.val v} where
  forward v := ⟨v.val, (joined_anchor_class data v.val).mp (Quotient.exact v.property)⟩
  backward v := ⟨v.val, Quotient.sound ((joined_anchor_class data v.val).mpr v.property)⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

theorem anchor_block_kernel {anchor : V} (vertices : FiniteListing V)
    (data : UnrootedAnchorPartitionData V anchor) (mass : V → Nat) (t : Nat) :
    blockMassKernel
      (partitionBlockListing vertices (joinUnrootedAnchorPartition data) (Quotient.mk _ anchor))
      (fun v => mass v.val) t =
      blockMassKernel (subtypeListing vertices data.fst.val) (fun v => mass v.val) t :=
  block_mass_kernel_relabel
    (partitionBlockListing vertices (joinUnrootedAnchorPartition data) (Quotient.mk _ anchor))
    (subtypeListing vertices data.fst.val) (anchorBlockFiberLabels data)
    (fun v => mass v.val) (fun v => mass v.val) (fun _ => rfl) t

def anchorComplementFiberLabels {anchor : V} (data : UnrootedAnchorPartitionData V anchor)
    (block : Quotient data.snd) :
    LabelIso (PartitionBlock data.snd block)
      (PartitionBlock (joinUnrootedAnchorPartition data) (anchorComplementQuotient data block)) where
  forward v := ⟨v.val.val, by
    exact congrArg (anchorComplementQuotient data) v.property⟩
  backward v := by
    have absent : ¬ data.fst.val v.val := by
      intro member
      have tags := congrArg (anchorQuotientForward data) v.property
      have right := anchor_quotient_forward_backward data (Sum.inr block)
      change anchorQuotientForward data (anchorComplementQuotient data block) = Sum.inr block at right
      have left : anchorQuotientForward data (Quotient.mk _ v.val) = Sum.inl () := by
        change anchorVertexTag data v.val = Sum.inl ()
        unfold anchorVertexTag
        rw [dif_pos member]
      have impossible : Sum.inl () = Sum.inr block := left.symm.trans (tags.trans right)
      cases impossible
    refine ⟨⟨v.val, absent⟩, ?_⟩
    have tags := congrArg (anchorQuotientForward data) v.property
    have right := anchor_quotient_forward_backward data (Sum.inr block)
    change anchorQuotientForward data (anchorComplementQuotient data block) = Sum.inr block at right
    have typed : Sum.inr (α := Unit) (Quotient.mk data.snd ⟨v.val, absent⟩) = Sum.inr block := by
      have left : anchorQuotientForward data (Quotient.mk _ v.val) =
          Sum.inr (Quotient.mk data.snd ⟨v.val, absent⟩) := by
        change anchorVertexTag data v.val = _
        unfold anchorVertexTag
        rw [dif_neg absent]
      exact left.symm.trans (tags.trans right)
    exact Sum.inr.inj typed
  left_inverse _ := rfl
  right_inverse _ := rfl

theorem anchor_complement_block_kernel {anchor : V} (vertices : FiniteListing V)
    (data : UnrootedAnchorPartitionData V anchor) (mass : V → Nat) (block : Quotient data.snd) (t : Nat) :
    blockMassKernel
      (partitionBlockListing (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd block)
      (fun v => mass v.val.val) t =
      blockMassKernel
        (partitionBlockListing vertices (joinUnrootedAnchorPartition data) (anchorComplementQuotient data block))
        (fun v => mass v.val) t :=
  block_mass_kernel_relabel
    (partitionBlockListing (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd block)
    (partitionBlockListing vertices (joinUnrootedAnchorPartition data) (anchorComplementQuotient data block))
    (anchorComplementFiberLabels data block)
    (fun v => mass v.val.val) (fun v => mass v.val) (fun _ => rfl) t

end ReducibleFlow.Formal

