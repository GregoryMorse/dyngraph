module
public import AnchorKernelAssembly

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u}

open Classical

noncomputable def anchorBlockTotalMass {anchor : V} (vertices : FiniteListing V)
    (data : UnrootedAnchorPartitionData V anchor) (mass : V → Nat) : Nat :=
  ((subtypeListing vertices data.fst.val).elements.map (fun v => mass v.val)).sum

theorem anchor_block_total_mass {anchor : V} (vertices : FiniteListing V)
    (data : UnrootedAnchorPartitionData V anchor) (mass : V → Nat) :
    ((partitionBlockListing vertices (joinUnrootedAnchorPartition data) (Quotient.mk _ anchor)).elements.map
      (fun v => mass v.val)).sum = anchorBlockTotalMass vertices data mass :=
  weighted_sum_relabel _ _ (anchorBlockFiberLabels data) _ _ (fun _ => rfl)

theorem anchor_complement_block_total_mass {anchor : V} (vertices : FiniteListing V)
    (data : UnrootedAnchorPartitionData V anchor) (mass : V → Nat) (block : Quotient data.snd) :
    ((partitionBlockListing vertices (joinUnrootedAnchorPartition data)
        (anchorComplementQuotient data block)).elements.map (fun v => mass v.val)).sum =
      ((partitionBlockListing (subtypeListing vertices (fun v => ¬ data.fst.val v))
        data.snd block).elements.map (fun v => mass v.val.val)).sum :=
  weighted_sum_relabel _ _ (anchorComplementFiberLabels data block).symm _ _ (fun _ => rfl)

abbrev AnchorMassVectorParts {anchor : V} (vertices : FiniteListing V)
    (data : UnrootedAnchorPartitionData V anchor) (mass : V → Nat) :=
  Fin (anchorBlockTotalMass vertices data mass + 1) ×
    PartitionMassVector (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd (fun v => mass v.val)

noncomputable def splitAnchorMassVector {anchor : V} (vertices : FiniteListing V)
    (data : UnrootedAnchorPartitionData V anchor) (mass : V → Nat)
    (vector : PartitionMassVector vertices (joinUnrootedAnchorPartition data) mass) :
    AnchorMassVectorParts vertices data mass :=
  (⟨(vector (Quotient.mk _ anchor)).val, by
    rw [← anchor_block_total_mass vertices data mass]
    exact (vector (Quotient.mk _ anchor)).isLt⟩,
  fun block => ⟨(vector (anchorComplementQuotient data block)).val, by
    rw [← anchor_complement_block_total_mass vertices data mass block]
    exact (vector (anchorComplementQuotient data block)).isLt⟩)

theorem anchor_quotient_of_left_tag {anchor : V} (data : UnrootedAnchorPartitionData V anchor)
    (block : Quotient (joinUnrootedAnchorPartition data)) (tag : anchorQuotientForward data block = Sum.inl ()) :
    block = Quotient.mk _ anchor := by
  have inverse := (anchor_quotient_backward_forward data block).symm
  rw [tag] at inverse
  exact inverse

theorem anchor_quotient_of_right_tag {anchor : V} (data : UnrootedAnchorPartitionData V anchor)
    (block : Quotient (joinUnrootedAnchorPartition data)) (rest : Quotient data.snd)
    (tag : anchorQuotientForward data block = Sum.inr rest) :
    block = anchorComplementQuotient data rest := by
  have inverse := (anchor_quotient_backward_forward data block).symm
  rw [tag] at inverse
  exact inverse

noncomputable def joinAnchorMassVector {anchor : V} (vertices : FiniteListing V)
    (data : UnrootedAnchorPartitionData V anchor) (mass : V → Nat)
    (parts : AnchorMassVectorParts vertices data mass) :
    PartitionMassVector vertices (joinUnrootedAnchorPartition data) mass :=
  fun block => ⟨anchorAssignedMasses data parts.fst.val (fun rest => (parts.snd rest).val) block, by
    cases tag : anchorQuotientForward data block with
    | inl value =>
      cases value
      have same := anchor_quotient_of_left_tag data block tag
      unfold anchorAssignedMasses
      rw [tag, same, anchor_block_total_mass vertices data mass]
      exact parts.fst.isLt
    | inr rest =>
      have same := anchor_quotient_of_right_tag data block rest tag
      unfold anchorAssignedMasses
      rw [tag, same, anchor_complement_block_total_mass vertices data mass rest]
      exact (parts.snd rest).isLt⟩

theorem join_split_anchor_mass_vector {anchor : V} (vertices : FiniteListing V)
    (data : UnrootedAnchorPartitionData V anchor) (mass : V → Nat)
    (vector : PartitionMassVector vertices (joinUnrootedAnchorPartition data) mass) :
    joinAnchorMassVector vertices data mass (splitAnchorMassVector vertices data mass vector) = vector := by
  funext block
  apply Fin.ext
  change anchorAssignedMasses data (vector (Quotient.mk _ anchor)).val
    (fun rest => (vector (anchorComplementQuotient data rest)).val) block = (vector block).val
  unfold anchorAssignedMasses
  cases tag : anchorQuotientForward data block with
  | inl value =>
    cases value
    rw [anchor_quotient_of_left_tag data block tag]
  | inr rest => rw [anchor_quotient_of_right_tag data block rest tag]

theorem split_join_anchor_mass_vector {anchor : V} (vertices : FiniteListing V)
    (data : UnrootedAnchorPartitionData V anchor) (mass : V → Nat)
    (parts : AnchorMassVectorParts vertices data mass) :
    splitAnchorMassVector vertices data mass (joinAnchorMassVector vertices data mass parts) = parts := by
  apply Prod.ext
  · apply Fin.ext
    exact anchor_assigned_mass_at_anchor data parts.fst.val (fun rest => (parts.snd rest).val)
  · funext block
    apply Fin.ext
    exact anchor_assigned_mass_at_complement data parts.fst.val (fun rest => (parts.snd rest).val) block

noncomputable def anchorMassVectorLabels {anchor : V} (vertices : FiniteListing V)
    (data : UnrootedAnchorPartitionData V anchor) (mass : V → Nat) :
    LabelIso (PartitionMassVector vertices (joinUnrootedAnchorPartition data) mass)
      (AnchorMassVectorParts vertices data mass) :=
  ⟨splitAnchorMassVector vertices data mass, joinAnchorMassVector vertices data mass,
    join_split_anchor_mass_vector vertices data mass, split_join_anchor_mass_vector vertices data mass⟩

theorem weighted_product_sum_integer {A : Type u} {B : Type w}
    (first : FiniteListing A) (second : FiniteListing B) (weight : A × B → Int) :
    ((productListing first second).elements.map weight).sum =
      (first.elements.map (fun a => (second.elements.map (fun b => weight (a, b))).sum)).sum := by
  change ((listProduct first.elements second.elements).map weight).sum = _
  induction first.elements with
  | nil => rfl
  | cons a labels ih =>
    change (((second.elements.map (fun b => (a, b))) ++ listProduct labels second.elements).map weight).sum = _
    simp only [List.map_append, List.sum_append, List.map_map, ih, List.map_cons, List.sum_cons]
    rfl

/-- Exact weighted assembly on a fixed unordered anchor partition:
the block mass and the complement mass vector are independent finite
choices, and their coefficient and sorted output state factor correctly. -/
theorem anchored_partition_mass_vector_sum {anchor : V} (vertices : FiniteListing V)
    (data : UnrootedAnchorPartitionData V anchor) (mass : V → Nat) (value : List Nat → Int) :
    ((partitionMassVectorListing vertices (joinUnrootedAnchorPartition data) mass).elements.map
      (fun vector => partitionKernelCoefficient vertices (joinUnrootedAnchorPartition data) mass vector *
        value (partitionSortedMassState vertices (joinUnrootedAnchorPartition data) mass vector))).sum =
      ((finListing (anchorBlockTotalMass vertices data mass + 1)).elements.map (fun t =>
        ((partitionMassVectorListing (subtypeListing vertices (fun v => ¬ data.fst.val v))
          data.snd (fun v => mass v.val)).elements.map (fun suffix =>
            blockMassKernel (subtypeListing vertices data.fst.val) (fun v => mass v.val) t.val *
              partitionKernelCoefficient (subtypeListing vertices (fun v => ¬ data.fst.val v))
                data.snd (fun v => mass v.val) suffix *
              value (sortedMassList (t.val :: partitionSortedMassState
                (subtypeListing vertices (fun v => ¬ data.fst.val v))
                data.snd (fun v => mass v.val) suffix)))).sum)).sum := by
  let first := finListing (anchorBlockTotalMass vertices data mass + 1)
  let second := partitionMassVectorListing (subtypeListing vertices (fun v => ¬ data.fst.val v))
    data.snd (fun v => mass v.val)
  let original : PartitionMassVector vertices (joinUnrootedAnchorPartition data) mass → Int :=
    fun vector => partitionKernelCoefficient vertices (joinUnrootedAnchorPartition data) mass vector *
      value (partitionSortedMassState vertices (joinUnrootedAnchorPartition data) mass vector)
  let separated : AnchorMassVectorParts vertices data mass → Int := fun parts =>
    blockMassKernel (subtypeListing vertices data.fst.val) (fun v => mass v.val) parts.fst.val *
      partitionKernelCoefficient (subtypeListing vertices (fun v => ¬ data.fst.val v))
        data.snd (fun v => mass v.val) parts.snd *
      value (sortedMassList (parts.fst.val :: partitionSortedMassState
        (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd (fun v => mass v.val) parts.snd))
  have factors : ∀ parts, original (joinAnchorMassVector vertices data mass parts) = separated parts := by
    intro parts
    change partitionAssignedKernelProduct vertices (joinUnrootedAnchorPartition data) mass
      (anchorAssignedMasses data parts.fst.val (fun block => (parts.snd block).val)) *
      value (partitionAssignedMassState vertices (joinUnrootedAnchorPartition data)
        (anchorAssignedMasses data parts.fst.val (fun block => (parts.snd block).val))) = _
    rw [anchor_assigned_kernel_product vertices data mass parts.fst.val (fun block => (parts.snd block).val),
      anchor_assigned_mass_state vertices data parts.fst.val (fun block => (parts.snd block).val)]
    rfl
  have transported := weighted_sum_relabel_integer
    (partitionMassVectorListing vertices (joinUnrootedAnchorPartition data) mass)
    (productListing first second) (anchorMassVectorLabels vertices data mass) original separated
    (fun vector => by
      have factor := factors (splitAnchorMassVector vertices data mass vector)
      rw [join_split_anchor_mass_vector vertices data mass vector] at factor
      exact factor)
  exact transported.trans (weighted_product_sum_integer first second separated)

end ReducibleFlow.Formal

