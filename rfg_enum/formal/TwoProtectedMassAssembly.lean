module
public import TwoProtectedAnchorStates

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def twoProtectedMassAssemblySum (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (value : Nat → Nat → List Nat → Int) : Int :=
  ((separatedPartitionListing vertices a b).elements.map (fun partition =>
    ((partitionMassVectorListing vertices partition.val mass).elements.map (fun vector =>
      protectedPartitionKernelCoefficient vertices partition.val mass a b vector *
        value (vector (Quotient.mk partition.val a)).val (vector (Quotient.mk partition.val b)).val
          (twoProtectedOrdinaryMassState vertices partition.val a b (fun block => (vector block).val)))).sum)).sum

theorem anchored_two_protected_mass_vector_sum (vertices : FiniteListing V) (a b : V)
    (data : SeparatedAnchorPartitionData V a b) (mass : V → Nat) (value : Nat → Nat → List Nat → Int) :
    ((partitionMassVectorListing vertices (joinSeparatedAnchorPartition data).val mass).elements.map
      (fun vector => protectedPartitionKernelCoefficient vertices (joinSeparatedAnchorPartition data).val mass a b vector *
        value (vector (Quotient.mk _ a)).val (vector (Quotient.mk _ b)).val
          (twoProtectedOrdinaryMassState vertices (joinSeparatedAnchorPartition data).val a b
            (fun block => (vector block).val)))).sum =
      ((finListing (anchorBlockTotalMass vertices (forgetSeparatedAnchorData data) mass + 1)).elements.map (fun t =>
        ((partitionMassVectorListing (subtypeListing vertices (fun v => ¬ data.fst.val.val v))
          data.snd (fun v => mass v.val)).elements.map (fun suffix =>
          fixedRootMassKernel (subtypeListing vertices data.fst.val.val) (fun v => mass v.val)
            ⟨a, data.fst.val.property⟩ t.val *
            singleProtectedAssignedKernelProduct (subtypeListing vertices (fun v => ¬ data.fst.val.val v))
              data.snd (fun v => mass v.val) (separatedComplementMark data.fst) (fun block => (suffix block).val) *
              value t.val (suffix (Quotient.mk data.snd (separatedComplementMark data.fst))).val
                (singleProtectedOrdinaryMassState (subtypeListing vertices (fun v => ¬ data.fst.val.val v))
                  data.snd (separatedComplementMark data.fst) (fun block => (suffix block).val)))).sum)).sum := by
  let anchorData : UnrootedAnchorPartitionData V a := ⟨data.fst.val, data.snd⟩
  let first := finListing (anchorBlockTotalMass vertices anchorData mass + 1)
  let second := partitionMassVectorListing (subtypeListing vertices (fun v => ¬ data.fst.val.val v))
    data.snd (fun v => mass v.val)
  let original : PartitionMassVector vertices (joinUnrootedAnchorPartition anchorData) mass → Int := fun vector =>
    protectedPartitionKernelCoefficient vertices (joinUnrootedAnchorPartition anchorData) mass a b vector *
      value (vector (Quotient.mk _ a)).val (vector (Quotient.mk _ b)).val
        (twoProtectedOrdinaryMassState vertices (joinUnrootedAnchorPartition anchorData) a b
          (fun block => (vector block).val))
  let separated : AnchorMassVectorParts vertices anchorData mass → Int := fun parts =>
    fixedRootMassKernel (subtypeListing vertices data.fst.val.val) (fun v => mass v.val)
      ⟨a, data.fst.val.property⟩ parts.fst.val *
      singleProtectedAssignedKernelProduct (subtypeListing vertices (fun v => ¬ data.fst.val.val v))
        data.snd (fun v => mass v.val) (separatedComplementMark data.fst) (fun block => (parts.snd block).val) *
      value parts.fst.val (parts.snd (Quotient.mk data.snd (separatedComplementMark data.fst))).val
        (singleProtectedOrdinaryMassState (subtypeListing vertices (fun v => ¬ data.fst.val.val v))
          data.snd (separatedComplementMark data.fst) (fun block => (parts.snd block).val))
  have factors : ∀ parts, original (joinAnchorMassVector vertices anchorData mass parts) = separated parts := by
    intro parts
    unfold original
    have different : Quotient.mk (joinUnrootedAnchorPartition anchorData) a ≠
        Quotient.mk (joinUnrootedAnchorPartition anchorData) b := (joinSeparatedAnchorPartition data).property
    rw [protected_partition_kernel_assigned vertices (joinUnrootedAnchorPartition anchorData) mass a b _ different]
    let suffix : Quotient data.snd → Nat := fun block => (parts.snd block).val
    let assigned := anchorAssignedMasses anchorData parts.fst.val suffix
    have kernels : twoProtectedAssignedKernelProduct vertices (joinUnrootedAnchorPartition anchorData) mass a b assigned =
        fixedRootMassKernel (subtypeListing vertices data.fst.val.val) (fun v => mass v.val)
          ⟨a, data.fst.val.property⟩ parts.fst.val *
        singleProtectedAssignedKernelProduct (subtypeListing vertices (fun v => ¬ data.fst.val.val v))
          data.snd (fun v => mass v.val) (separatedComplementMark data.fst) suffix :=
      anchor_two_protected_kernel_product vertices a b data mass parts.fst.val suffix
    have firstMass : assigned (Quotient.mk (joinUnrootedAnchorPartition anchorData) a) = parts.fst.val :=
      anchor_assigned_mass_at_anchor anchorData parts.fst.val suffix
    have secondMass : assigned (Quotient.mk (joinUnrootedAnchorPartition anchorData) b) =
        suffix (Quotient.mk data.snd (separatedComplementMark data.fst)) :=
      anchor_two_protected_second_mass a b data parts.fst.val suffix
    have ordinary : twoProtectedOrdinaryMassState vertices (joinUnrootedAnchorPartition anchorData) a b assigned =
        singleProtectedOrdinaryMassState (subtypeListing vertices (fun v => ¬ data.fst.val.val v))
          data.snd (separatedComplementMark data.fst) suffix :=
      anchor_two_ordinary_mass_state vertices a b data parts.fst.val suffix
    change twoProtectedAssignedKernelProduct vertices (joinUnrootedAnchorPartition anchorData) mass a b assigned *
      value (assigned (Quotient.mk _ a)) (assigned (Quotient.mk _ b))
        (twoProtectedOrdinaryMassState vertices (joinUnrootedAnchorPartition anchorData) a b assigned) = _
    rw [kernels, firstMass, secondMass, ordinary]
  have transported := weighted_sum_relabel_integer
    (partitionMassVectorListing vertices (joinUnrootedAnchorPartition anchorData) mass)
    (productListing first second) (anchorMassVectorLabels vertices anchorData mass) original separated
    (fun vector => by
      have factor := factors (splitAnchorMassVector vertices anchorData mass vector)
      rw [join_split_anchor_mass_vector vertices anchorData mass vector] at factor
      exact factor)
  exact transported.trans (weighted_product_sum_integer first second separated)

/-- The two protected blocks are removed successively; all remaining blocks use the ordinary
assembly. The equality includes every mass vector and each unordered partition exactly once. -/
theorem two_protected_mass_assembly_anchor_recurrence (vertices : FiniteListing V) (a b : V)
    (mass : V → Nat) (value : Nat → Nat → List Nat → Int) :
    twoProtectedMassAssemblySum vertices mass a b value =
      ((separatedAnchorBlockListing vertices a b).elements.map (fun block =>
        ((finListing (((subtypeListing vertices block.val.val).elements.map (fun v => mass v.val)).sum + 1)).elements.map
          (fun t => fixedRootMassKernel (subtypeListing vertices block.val.val) (fun v => mass v.val)
            ⟨a, block.val.property⟩ t.val *
            singleProtectedMassAssemblySum (subtypeListing vertices (fun v => ¬ block.val.val v))
              (fun v => mass v.val) (separatedComplementMark block) (value t.val))).sum)).sum := by
  unfold twoProtectedMassAssemblySum
  rw [separated_partition_anchor_sum vertices a b]
  apply congrArg List.sum
  apply List.map_congr_left
  intro block _
  let complement := subtypeListing vertices (fun v => ¬ block.val.val v)
  let totals := finListing (((subtypeListing vertices block.val.val).elements.map (fun v => mass v.val)).sum + 1)
  let partitions := unrootedPartitionListing complement
  let rows : Setoid {v : V // ¬ block.val.val v} →
      Fin (((subtypeListing vertices block.val.val).elements.map (fun v => mass v.val)).sum + 1) → Int :=
    fun rest t => ((partitionMassVectorListing complement rest (fun v => mass v.val)).elements.map
      (fun suffix => fixedRootMassKernel (subtypeListing vertices block.val.val) (fun v => mass v.val)
        ⟨a, block.val.property⟩ t.val *
          singleProtectedAssignedKernelProduct complement rest (fun v => mass v.val)
            (separatedComplementMark block) (fun cls => (suffix cls).val) *
          value t.val (suffix (Quotient.mk rest (separatedComplementMark block))).val
            (singleProtectedOrdinaryMassState complement rest (separatedComplementMark block)
              (fun cls => (suffix cls).val)))).sum
  have expanded :
      (partitions.elements.map (fun rest =>
        ((partitionMassVectorListing vertices (joinSeparatedAnchorPartition ⟨block, rest⟩).val mass).elements.map
          (fun vector => protectedPartitionKernelCoefficient vertices (joinSeparatedAnchorPartition ⟨block, rest⟩).val
            mass a b vector * value (vector (Quotient.mk _ a)).val (vector (Quotient.mk _ b)).val
              (twoProtectedOrdinaryMassState vertices (joinSeparatedAnchorPartition ⟨block, rest⟩).val a b
                (fun cls => (vector cls).val)))).sum)).sum =
      (partitions.elements.map (fun rest => (totals.elements.map (rows rest)).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro rest _
    exact anchored_two_protected_mass_vector_sum vertices a b ⟨block, rest⟩ mass value
  rw [expanded, sum_map_exchange_integer partitions.elements totals.elements rows]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  unfold singleProtectedMassAssemblySum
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

