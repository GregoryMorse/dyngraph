module
public import AnchorProtectedKernels
public import MassAssemblyRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def singleProtectedAssignedKernelProduct (vertices : FiniteListing V)
    (partition : Setoid V) (mass : V → Nat) (root : V) (assigned : Quotient partition → Nat) : Int :=
  ((quotientListing vertices partition).elements.map (fun block =>
    if block = Quotient.mk partition root then
      fixedRootMassKernel (partitionBlockListing vertices partition (Quotient.mk partition root))
        (fun v => mass v.val) ⟨root, rfl⟩ (assigned block)
    else blockMassKernel (partitionBlockListing vertices partition block) (fun v => mass v.val)
      (assigned block))).prod

noncomputable def singleProtectedOrdinaryMassState (vertices : FiniteListing V)
    (partition : Setoid V) (root : V) (assigned : Quotient partition → Nat) : List Nat :=
  sortedMassList
    ((subtypeListing (quotientListing vertices partition) (fun block => block ≠ Quotient.mk partition root)).elements.map
      (fun block => assigned block.val))

theorem anchor_single_protected_kernel_product {anchor : V} (vertices : FiniteListing V)
    (data : UnrootedAnchorPartitionData V anchor) (mass : V → Nat)
    (t : Nat) (suffix : Quotient data.snd → Nat) :
    singleProtectedAssignedKernelProduct vertices (joinUnrootedAnchorPartition data) mass anchor
      (anchorAssignedMasses data t suffix) =
      fixedRootMassKernel (subtypeListing vertices data.fst.val) (fun v => mass v.val)
        ⟨anchor, data.fst.property⟩ t *
      partitionAssignedKernelProduct (subtypeListing vertices (fun v => ¬ data.fst.val v))
        data.snd (fun v => mass v.val) suffix := by
  let source := quotientListing vertices (joinUnrootedAnchorPartition data)
  let rest := quotientListing (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd
  let first : Quotient (joinUnrootedAnchorPartition data) → Int := fun block =>
    if block = Quotient.mk _ anchor then
      fixedRootMassKernel (partitionBlockListing vertices (joinUnrootedAnchorPartition data) (Quotient.mk _ anchor))
        (fun v => mass v.val) ⟨anchor, rfl⟩ (anchorAssignedMasses data t suffix block)
    else blockMassKernel (partitionBlockListing vertices (joinUnrootedAnchorPartition data) block)
      (fun v => mass v.val) (anchorAssignedMasses data t suffix block)
  let second : Sum Unit (Quotient data.snd) → Int := fun label => first (anchorQuotientBackward data label)
  have products := weighted_product_relabel_integer source (sumListing unitListing rest)
    (anchorQuotientLabels data) first second (fun block => by
      change first block = first (anchorQuotientBackward data (anchorQuotientForward data block))
      rw [anchor_quotient_backward_forward data block])
  change (source.elements.map first).prod = _
  rw [products]
  simp only [sumListing, List.map_append, List.map_map, List.prod_append, unitListing,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Int.mul_one]
  change first (Quotient.mk _ anchor) *
    (rest.elements.map (fun block => first (anchorComplementQuotient data block))).prod = _
  have root : first (Quotient.mk _ anchor) =
      fixedRootMassKernel (subtypeListing vertices data.fst.val) (fun v => mass v.val)
        ⟨anchor, data.fst.property⟩ t := by
    unfold first
    rw [if_pos rfl, anchor_assigned_mass_at_anchor data t suffix]
    exact anchor_fixed_root_kernel vertices data mass t
  rw [root]
  apply congrArg (fun value => fixedRootMassKernel (subtypeListing vertices data.fst.val)
    (fun v => mass v.val) ⟨anchor, data.fst.property⟩ t * value)
  apply congrArg List.prod
  apply List.map_congr_left
  intro block _
  unfold first
  rw [if_neg (anchor_complement_quotient_not_anchor data block),
    anchor_assigned_mass_at_complement data t suffix block]
  exact (anchor_complement_block_kernel vertices data mass block (suffix block)).symm

noncomputable def singleProtectedMassAssemblySum (vertices : FiniteListing V) (mass : V → Nat)
    (root : V) (value : Nat → List Nat → Int) : Int :=
  ((unrootedPartitionListing vertices).elements.map (fun partition =>
    ((partitionMassVectorListing vertices partition mass).elements.map (fun vector =>
      singleProtectedAssignedKernelProduct vertices partition mass root (fun block => (vector block).val) *
        value (vector (Quotient.mk partition root)).val
          (singleProtectedOrdinaryMassState vertices partition root (fun block => (vector block).val)))).sum)).sum

theorem anchored_single_protected_mass_vector_sum {anchor : V} (vertices : FiniteListing V)
    (data : UnrootedAnchorPartitionData V anchor) (mass : V → Nat) (value : Nat → List Nat → Int) :
    ((partitionMassVectorListing vertices (joinUnrootedAnchorPartition data) mass).elements.map
      (fun vector => singleProtectedAssignedKernelProduct vertices (joinUnrootedAnchorPartition data) mass anchor
        (fun block => (vector block).val) * value (vector (Quotient.mk _ anchor)).val
          (singleProtectedOrdinaryMassState vertices (joinUnrootedAnchorPartition data) anchor
            (fun block => (vector block).val)))).sum =
      ((finListing (anchorBlockTotalMass vertices data mass + 1)).elements.map (fun t =>
        ((partitionMassVectorListing (subtypeListing vertices (fun v => ¬ data.fst.val v))
          data.snd (fun v => mass v.val)).elements.map (fun suffix =>
          fixedRootMassKernel (subtypeListing vertices data.fst.val) (fun v => mass v.val)
            ⟨anchor, data.fst.property⟩ t.val *
            partitionKernelCoefficient (subtypeListing vertices (fun v => ¬ data.fst.val v))
              data.snd (fun v => mass v.val) suffix *
              value t.val (partitionSortedMassState (subtypeListing vertices (fun v => ¬ data.fst.val v))
                data.snd (fun v => mass v.val) suffix))).sum)).sum := by
  let first := finListing (anchorBlockTotalMass vertices data mass + 1)
  let second := partitionMassVectorListing (subtypeListing vertices (fun v => ¬ data.fst.val v))
    data.snd (fun v => mass v.val)
  let original : PartitionMassVector vertices (joinUnrootedAnchorPartition data) mass → Int := fun vector =>
    singleProtectedAssignedKernelProduct vertices (joinUnrootedAnchorPartition data) mass anchor
      (fun block => (vector block).val) * value (vector (Quotient.mk _ anchor)).val
        (singleProtectedOrdinaryMassState vertices (joinUnrootedAnchorPartition data) anchor
          (fun block => (vector block).val))
  let separated : AnchorMassVectorParts vertices data mass → Int := fun parts =>
    fixedRootMassKernel (subtypeListing vertices data.fst.val) (fun v => mass v.val)
      ⟨anchor, data.fst.property⟩ parts.fst.val *
      partitionKernelCoefficient (subtypeListing vertices (fun v => ¬ data.fst.val v))
        data.snd (fun v => mass v.val) parts.snd *
        value parts.fst.val (partitionSortedMassState (subtypeListing vertices (fun v => ¬ data.fst.val v))
          data.snd (fun v => mass v.val) parts.snd)
  have factors : ∀ parts, original (joinAnchorMassVector vertices data mass parts) = separated parts := by
    intro parts
    change singleProtectedAssignedKernelProduct vertices (joinUnrootedAnchorPartition data) mass anchor
      (anchorAssignedMasses data parts.fst.val (fun block => (parts.snd block).val)) *
        value (anchorAssignedMasses data parts.fst.val (fun block => (parts.snd block).val) (Quotient.mk _ anchor))
          (singleProtectedOrdinaryMassState vertices (joinUnrootedAnchorPartition data) anchor
            (anchorAssignedMasses data parts.fst.val (fun block => (parts.snd block).val))) = _
    rw [anchor_single_protected_kernel_product vertices data mass parts.fst.val (fun block => (parts.snd block).val),
      anchor_assigned_mass_at_anchor data parts.fst.val (fun block => (parts.snd block).val)]
    change _ * value parts.fst.val
      (sortedMassList ((subtypeListing (quotientListing vertices (joinUnrootedAnchorPartition data))
        (fun block => block ≠ Quotient.mk _ anchor)).elements.map
        (fun block => anchorAssignedMasses data parts.fst.val (fun b => (parts.snd b).val) block.val))) = _
    rw [anchor_assigned_ordinary_mass_state vertices data parts.fst.val (fun block => (parts.snd block).val)]
    rfl
  have transported := weighted_sum_relabel_integer
    (partitionMassVectorListing vertices (joinUnrootedAnchorPartition data) mass)
    (productListing first second) (anchorMassVectorLabels vertices data mass) original separated
    (fun vector => by
      have factor := factors (splitAnchorMassVector vertices data mass vector)
      rw [join_split_anchor_mass_vector vertices data mass vector] at factor
      exact factor)
  exact transported.trans (weighted_product_sum_integer first second separated)

theorem single_protected_mass_assembly_anchor_recurrence (vertices : FiniteListing V) (root : V)
    (mass : V → Nat) (value : Nat → List Nat → Int) :
    singleProtectedMassAssemblySum vertices mass root value =
      ((unrootedAnchorBlockListing vertices root).elements.map (fun block =>
        ((finListing (((subtypeListing vertices block.val).elements.map (fun v => mass v.val)).sum + 1)).elements.map
          (fun t => fixedRootMassKernel (subtypeListing vertices block.val) (fun v => mass v.val)
            ⟨root, block.property⟩ t.val *
            massAssemblySum (subtypeListing vertices (fun v => ¬ block.val v)) (fun v => mass v.val)
              (value t.val))).sum)).sum := by
  unfold singleProtectedMassAssemblySum
  rw [unrooted_partition_anchor_sum vertices root]
  apply congrArg List.sum
  apply List.map_congr_left
  intro block _
  let complement := subtypeListing vertices (fun v => ¬ block.val v)
  let totals := finListing (((subtypeListing vertices block.val).elements.map (fun v => mass v.val)).sum + 1)
  let partitions := unrootedPartitionListing complement
  let rows : Setoid {v : V // ¬ block.val v} →
      Fin (((subtypeListing vertices block.val).elements.map (fun v => mass v.val)).sum + 1) → Int :=
    fun rest t => ((partitionMassVectorListing complement rest (fun v => mass v.val)).elements.map
      (fun suffix => fixedRootMassKernel (subtypeListing vertices block.val) (fun v => mass v.val)
        ⟨root, block.property⟩ t.val * partitionKernelCoefficient complement rest (fun v => mass v.val) suffix *
        value t.val (partitionSortedMassState complement rest (fun v => mass v.val) suffix))).sum
  have expanded :
      (partitions.elements.map (fun rest =>
        ((partitionMassVectorListing vertices (joinUnrootedAnchorPartition ⟨block, rest⟩) mass).elements.map
          (fun vector => singleProtectedAssignedKernelProduct vertices (joinUnrootedAnchorPartition ⟨block, rest⟩)
            mass root (fun cls => (vector cls).val) * value (vector (Quotient.mk _ root)).val
              (singleProtectedOrdinaryMassState vertices (joinUnrootedAnchorPartition ⟨block, rest⟩)
                root (fun cls => (vector cls).val)))).sum)).sum =
      (partitions.elements.map (fun rest => (totals.elements.map (rows rest)).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro rest _
    exact anchored_single_protected_mass_vector_sum vertices ⟨block, rest⟩ mass value
  rw [expanded, sum_map_exchange_integer partitions.elements totals.elements rows]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  unfold massAssemblySum
  rw [← sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rest _
  unfold rows
  rw [← sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro suffix _
  exact Int.mul_assoc _ _ _

end ReducibleFlow.Formal

