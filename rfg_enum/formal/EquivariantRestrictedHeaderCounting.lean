module
public import EquivariantAcyclicHeaderRelabeling
public import RestrictedPartitionRegionTransport
public import EquivariantHeaderSourceRecurrence
public import InvariantPredicateRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {T : Type w}

noncomputable def complementRestrictedPartitionBlockLabels
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val) :
    LabelIso (Quotient (restrictSetPartition partition.val (fun v => ¬ selected.val v)))
      {block : Quotient partition.val //
        ¬ (equivariantPartitionBlockSelection partition selected saturated).val block} := by
  let complement := complementInvariantPredicate permutation selected
  let complementSaturated := complementPartitionSaturated partition.val selected.val saturated
  have membership : ∀ block : Quotient (restrictSetPartition partition.val complement.val),
      ¬ (equivariantPartitionBlockSelection partition selected saturated).val
        (restrictedPartitionBlockEmbedding partition.val complement.val block) := by
    intro block
    induction block using Quotient.inductionOn with
    | h v => exact v.property
  have onto : ∀ block : {block : Quotient partition.val //
      ¬ (equivariantPartitionBlockSelection partition selected saturated).val block},
      ∃ source : Quotient (restrictSetPartition partition.val complement.val),
        restrictedPartitionBlockEmbedding partition.val complement.val source = block.val := by
    intro block
    rcases block with ⟨block, member⟩
    revert member
    induction block using Quotient.inductionOn with
    | h v =>
      intro member
      exact ⟨Quotient.mk _ ⟨v, member⟩, rfl⟩
  exact {
    forward := fun block => ⟨restrictedPartitionBlockEmbedding partition.val complement.val block, membership block⟩
    backward := fun block => Classical.choose (onto block)
    left_inverse := fun block => restricted_partition_block_embedding_injective partition.val complement.val
      (Classical.choose_spec (onto _))
    right_inverse := fun block => Subtype.ext (Classical.choose_spec (onto block)) }

theorem complement_restricted_partition_block_labels_commutes
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val)
    (block : Quotient (restrictSetPartition partition.val (fun v => ¬ selected.val v))) :
    (complementRestrictedPartitionBlockLabels partition selected saturated).forward
      ((equivariantPartitionBlockPermutation
        (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))).forward block) =
    (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
      (complementInvariantPredicate (equivariantPartitionBlockPermutation partition)
        (equivariantPartitionBlockSelection partition selected saturated))).forward
      ((complementRestrictedPartitionBlockLabels partition selected saturated).forward block) :=
  Subtype.ext (restricted_partition_block_embedding_commutes partition
    (complementInvariantPredicate permutation selected) block)

/-- The induced quotient of a saturated part has exactly the equivariant
acyclic header graphs of the corresponding selected original blocks. -/
theorem restricted_partition_acyclic_header_count (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val) :
    finiteCardinality ⟨equivariantAcyclicHeaderGraphListing (subtypeListing vertices selected.val)
      (quotientListing (subtypeListing vertices selected.val) (restrictSetPartition partition.val selected.val))
      (Quotient.mk (restrictSetPartition partition.val selected.val))
      (invariantSubsetPermutation permutation selected)
      (equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition selected))⟩ =
    finiteCardinality ⟨equivariantAcyclicHeaderGraphListing (subtypeListing vertices selected.val)
      (subtypeListing (quotientListing vertices partition.val)
        (equivariantPartitionBlockSelection partition selected saturated).val)
      (selectedHeaderOwner (Quotient.mk partition.val)
        (equivariantPartitionBlockSelection partition selected saturated).val)
      (invariantSubsetPermutation permutation selected)
      (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
        (equivariantPartitionBlockSelection partition selected saturated))⟩ := by
  let tails : LabelIso {v // selected.val v} {v // selected.val v} :=
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  exact equivariant_acyclic_header_count_relabel
    (subtypeListing vertices selected.val) (subtypeListing vertices selected.val)
    (quotientListing (subtypeListing vertices selected.val) (restrictSetPartition partition.val selected.val))
    (subtypeListing (quotientListing vertices partition.val)
      (equivariantPartitionBlockSelection partition selected saturated).val)
    tails (restrictedPartitionBlockLabels partition selected saturated)
    (Quotient.mk (restrictSetPartition partition.val selected.val))
    (selectedHeaderOwner (Quotient.mk partition.val)
      (equivariantPartitionBlockSelection partition selected saturated).val)
    (fun _ => Subtype.ext rfl)
    (invariantSubsetPermutation permutation selected) (invariantSubsetPermutation permutation selected)
    (equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition selected))
    (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
      (equivariantPartitionBlockSelection partition selected saturated))
    (fun _ => rfl) (restricted_partition_block_labels_commutes partition selected saturated)

theorem restricted_partition_cross_header_count (tails : FiniteListing T) (tailPermutation : LabelIso T T)
    (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) :
    finiteCardinality ⟨invariantPredicateListing
      (productListing tails (quotientListing (subtypeListing vertices selected.val)
        (restrictSetPartition partition.val selected.val)))
      (tailPermutation.product (equivariantPartitionBlockPermutation
        (equivariantPartitionRestriction partition selected)))⟩ =
    finiteCardinality ⟨invariantPredicateListing
      (productListing tails (subtypeListing (quotientListing vertices partition.val)
        (equivariantPartitionBlockSelection partition selected saturated).val))
      (tailPermutation.product (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
        (equivariantPartitionBlockSelection partition selected saturated)))⟩ := by
  let heads := restrictedPartitionBlockLabels partition selected saturated
  let labels : LabelIso (T × Quotient (restrictSetPartition partition.val selected.val))
      (T × {block : Quotient partition.val //
        (equivariantPartitionBlockSelection partition selected saturated).val block}) := {
    forward := fun pair => (pair.fst, heads.forward pair.snd)
    backward := fun pair => (pair.fst, heads.backward pair.snd)
    left_inverse := fun pair => Prod.ext rfl (heads.left_inverse pair.snd)
    right_inverse := fun pair => Prod.ext rfl (heads.right_inverse pair.snd) }
  exact invariant_predicate_count_relabel labels
    (productListing tails (quotientListing (subtypeListing vertices selected.val)
      (restrictSetPartition partition.val selected.val)))
    (productListing tails (subtypeListing (quotientListing vertices partition.val)
      (equivariantPartitionBlockSelection partition selected saturated).val))
    (tailPermutation.product (equivariantPartitionBlockPermutation
      (equivariantPartitionRestriction partition selected)))
    (tailPermutation.product (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
      (equivariantPartitionBlockSelection partition selected saturated)))
    (fun pair => Prod.ext rfl (restricted_partition_block_labels_commutes partition selected saturated pair.snd))

theorem restricted_partition_complement_acyclic_header_count (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val) :
    finiteCardinality ⟨equivariantAcyclicHeaderGraphListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (quotientListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (restrictSetPartition partition.val (fun v => ¬ selected.val v)))
      (Quotient.mk (restrictSetPartition partition.val (fun v => ¬ selected.val v)))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
      (equivariantPartitionBlockPermutation
        (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)))⟩ =
    finiteCardinality ⟨equivariantAcyclicHeaderGraphListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (subtypeListing (quotientListing vertices partition.val)
        (fun block => ¬ (equivariantPartitionBlockSelection partition selected saturated).val block))
      (complementHeaderOwner (Quotient.mk partition.val)
        (equivariantPartitionBlockSelection partition selected saturated).val)
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
      (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
        (complementInvariantPredicate (equivariantPartitionBlockPermutation partition)
          (equivariantPartitionBlockSelection partition selected saturated)))⟩ := by
  let tails : LabelIso {v // ¬ selected.val v} {v // ¬ selected.val v} :=
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  exact equivariant_acyclic_header_count_relabel
    (subtypeListing vertices (fun v => ¬ selected.val v)) (subtypeListing vertices (fun v => ¬ selected.val v))
    (quotientListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (restrictSetPartition partition.val (fun v => ¬ selected.val v)))
    (subtypeListing (quotientListing vertices partition.val)
      (fun block => ¬ (equivariantPartitionBlockSelection partition selected saturated).val block))
    tails (complementRestrictedPartitionBlockLabels partition selected saturated)
    (Quotient.mk (restrictSetPartition partition.val (fun v => ¬ selected.val v)))
    (complementHeaderOwner (Quotient.mk partition.val)
      (equivariantPartitionBlockSelection partition selected saturated).val)
    (fun _ => Subtype.ext rfl)
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
    (equivariantPartitionBlockPermutation
      (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)))
    (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
      (complementInvariantPredicate (equivariantPartitionBlockPermutation partition)
        (equivariantPartitionBlockSelection partition selected saturated)))
    (fun _ => rfl) (complement_restricted_partition_block_labels_commutes partition selected saturated)

/-- The source-sieve factor is a count on the actual complementary
restricted partition times the actual invariant allowed cross edges. -/
theorem equivariant_partition_selected_source_factor (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val) :
    equivariantSelectedSourceFactor vertices (quotientListing vertices partition.val) (Quotient.mk partition.val)
      permutation (equivariantPartitionBlockPermutation partition) (fun _ => rfl)
      (equivariantPartitionBlockSelection partition selected saturated) =
    finiteCardinality ⟨equivariantAcyclicHeaderGraphListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (quotientListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (restrictSetPartition partition.val (fun v => ¬ selected.val v)))
      (Quotient.mk (restrictSetPartition partition.val (fun v => ¬ selected.val v)))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
      (equivariantPartitionBlockPermutation
        (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)))⟩ *
    finiteCardinality ⟨invariantPredicateListing
      (productListing (subtypeListing vertices selected.val)
        (quotientListing (subtypeListing vertices (fun v => ¬ selected.val v))
          (restrictSetPartition partition.val (fun v => ¬ selected.val v))))
      ((invariantSubsetPermutation permutation selected).product
        (equivariantPartitionBlockPermutation
          (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))))⟩ := by
  have core := restricted_partition_complement_acyclic_header_count vertices partition selected saturated
  have cross := restricted_partition_cross_header_count (subtypeListing vertices selected.val)
    (invariantSubsetPermutation permutation selected) vertices partition
    (complementInvariantPredicate permutation selected) (complementPartitionSaturated partition.val selected.val saturated)
  rw [equivariant_partition_block_selection_complement partition selected saturated] at cross
  exact congr (congrArg Nat.mul core.symm) cross.symm

end ReducibleFlow.Formal

