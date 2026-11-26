module
public import EquivariantPartitionRegionFamilies
public import EquivariantSectionTransport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

noncomputable def pointedRegionTransportLabels (labels : LabelIso V W)
    (source : FiniteListing V) (target : FiniteListing W) : LabelIso (PointedRegion V) (PointedRegion W) where
  forward := transportPointedRegion labels target
  backward := transportPointedRegion labels.symm source
  left_inverse := transport_pointed_region_roundtrip labels source target
  right_inverse := transport_pointed_region_roundtrip labels.symm target source

theorem restricted_partition_block_selected {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val)
    (block : Quotient (restrictSetPartition partition.val selected.val)) :
    (equivariantPartitionBlockSelection partition selected saturated).val
      (restrictedPartitionBlockEmbedding partition.val selected.val block) := by
  induction block using Quotient.inductionOn with
  | h v => exact v.property

theorem restricted_partition_selected_block_surjective {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val)
    (block : {block : Quotient partition.val //
      (equivariantPartitionBlockSelection partition selected saturated).val block}) :
    ∃ source : Quotient (restrictSetPartition partition.val selected.val),
      restrictedPartitionBlockEmbedding partition.val selected.val source = block.val := by
  rcases block with ⟨block, member⟩
  revert member
  induction block using Quotient.inductionOn with
  | h v =>
    intro member
    exact ⟨Quotient.mk _ ⟨v, member⟩, rfl⟩

noncomputable def restrictedPartitionBlockLabels {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) :
    LabelIso (Quotient (restrictSetPartition partition.val selected.val))
      {block : Quotient partition.val // (equivariantPartitionBlockSelection partition selected saturated).val block} where
  forward block := ⟨restrictedPartitionBlockEmbedding partition.val selected.val block,
    restricted_partition_block_selected partition selected saturated block⟩
  backward block := Classical.choose (restricted_partition_selected_block_surjective partition selected saturated block)
  left_inverse _block := restricted_partition_block_embedding_injective partition.val selected.val
    (Classical.choose_spec (restricted_partition_selected_block_surjective partition selected saturated _))
  right_inverse block := Subtype.ext
    (Classical.choose_spec (restricted_partition_selected_block_surjective partition selected saturated block))

theorem restricted_partition_block_labels_commutes {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val)
    (block : Quotient (restrictSetPartition partition.val selected.val)) :
    (restrictedPartitionBlockLabels partition selected saturated).forward
      ((equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition selected)).forward block) =
    (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
      (equivariantPartitionBlockSelection partition selected saturated)).forward
        ((restrictedPartitionBlockLabels partition selected saturated).forward block) :=
  Subtype.ext (restricted_partition_block_embedding_commutes partition selected block)

theorem restricted_partition_fiber_member_selected {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val)
    (block : Quotient (restrictSetPartition partition.val selected.val))
    (v : V) (member : Quotient.mk partition.val v =
      restrictedPartitionBlockEmbedding partition.val selected.val block) : selected.val v := by
  revert v
  induction block using Quotient.inductionOn with
  | h a =>
    intro v member
    have same : Quotient.mk partition.val a.val = Quotient.mk partition.val v := member.symm
    exact (saturated a.val v (Quotient.exact same)).mp a.property

def restrictedPartitionFiberLabels {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val)
    (block : Quotient (restrictSetPartition partition.val selected.val)) :
    LabelIso (PartitionBlock (restrictSetPartition partition.val selected.val) block)
      (PartitionBlock partition.val (restrictedPartitionBlockEmbedding partition.val selected.val block)) where
  forward v := ⟨v.val.val, congrArg (restrictedPartitionBlockEmbedding partition.val selected.val) v.property⟩
  backward v := ⟨⟨v.val, restricted_partition_fiber_member_selected partition selected saturated block v.val v.property⟩,
    restricted_partition_block_embedding_injective partition.val selected.val v.property⟩
  left_inverse _v := Subtype.ext (Subtype.ext rfl)
  right_inverse _v := Subtype.ext rfl

noncomputable def restrictedPartitionPointedRegionLabels (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val)
    (block : Quotient (restrictSetPartition partition.val selected.val)) :
    LabelIso (PointedRegion (PartitionBlock (restrictSetPartition partition.val selected.val) block))
      (PointedRegion (PartitionBlock partition.val (restrictedPartitionBlockEmbedding partition.val selected.val block))) :=
  pointedRegionTransportLabels (restrictedPartitionFiberLabels partition selected saturated block)
    (partitionBlockListing (subtypeListing vertices selected.val) (restrictSetPartition partition.val selected.val) block)
    (partitionBlockListing vertices partition.val (restrictedPartitionBlockEmbedding partition.val selected.val block))

abbrev SelectedPartitionRegionFamily (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val) :=
  EquivariantSection
    (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
      (equivariantPartitionBlockSelection partition selected saturated))
    (fun block => PointedRegion (PartitionBlock partition.val block.val))
    (restrictedSectionStep (equivariantPartitionBlockPermutation partition)
      (equivariantPartitionBlockSelection partition selected saturated)
      (fun block => PointedRegion (PartitionBlock partition.val block))
      (equivariantPartitionRegionStep vertices partition))

theorem restricted_partition_region_steps_commute (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val)
    (block : Quotient (restrictSetPartition partition.val selected.val))
    (region : PointedRegion (PartitionBlock (restrictSetPartition partition.val selected.val) block)) :
    reindexedSectionStep (restrictedPartitionBlockLabels partition selected saturated)
      (equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition selected))
      (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
        (equivariantPartitionBlockSelection partition selected saturated))
      (restricted_partition_block_labels_commutes partition selected saturated)
      (fun block => PointedRegion (PartitionBlock partition.val block.val))
      (restrictedSectionStep (equivariantPartitionBlockPermutation partition)
        (equivariantPartitionBlockSelection partition selected saturated)
        (fun block => PointedRegion (PartitionBlock partition.val block))
        (equivariantPartitionRegionStep vertices partition)) block
      ((restrictedPartitionPointedRegionLabels vertices partition selected saturated block).forward region) =
    (restrictedPartitionPointedRegionLabels vertices partition selected saturated
      ((equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition selected)).forward block)).forward
      (equivariantPartitionRegionStep (subtypeListing vertices selected.val)
        (equivariantPartitionRestriction partition selected) block region) := by
  revert region
  induction block using Quotient.inductionOn with
  | h v =>
    intro region
    change transportPointedRegion (equivariantPartitionFiberStep partition (Quotient.mk partition.val v.val)) _
      (transportPointedRegion (restrictedPartitionFiberLabels partition selected saturated (Quotient.mk _ v)) _ region) =
      transportPointedRegion (restrictedPartitionFiberLabels partition selected saturated
        (Quotient.mk _ ((invariantSubsetPermutation permutation selected).forward v))) _
        (transportPointedRegion (equivariantPartitionFiberStep (equivariantPartitionRestriction partition selected)
          (Quotient.mk _ v)) _ region)
    apply pointed_region_ext <;> rfl

noncomputable def restrictedPartitionRegionFamilyLabels (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val) :
    LabelIso
      (EquivariantPartitionRegionFamily (subtypeListing vertices selected.val)
        (equivariantPartitionRestriction partition selected))
      (SelectedPartitionRegionFamily vertices partition selected saturated) :=
  (equivariantSectionFiberLabels
    (equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition selected))
    (fun block => PointedRegion (PartitionBlock (restrictSetPartition partition.val selected.val) block))
    (fun block => PointedRegion (PartitionBlock partition.val
      (restrictedPartitionBlockEmbedding partition.val selected.val block)))
    (equivariantPartitionRegionStep (subtypeListing vertices selected.val)
      (equivariantPartitionRestriction partition selected))
    (reindexedSectionStep (restrictedPartitionBlockLabels partition selected saturated) _ _
      (restricted_partition_block_labels_commutes partition selected saturated)
      (fun block => PointedRegion (PartitionBlock partition.val block.val))
      (restrictedSectionStep (equivariantPartitionBlockPermutation partition)
        (equivariantPartitionBlockSelection partition selected saturated)
        (fun block => PointedRegion (PartitionBlock partition.val block))
        (equivariantPartitionRegionStep vertices partition)))
    (restrictedPartitionPointedRegionLabels vertices partition selected saturated)
    (restricted_partition_region_steps_commute vertices partition selected saturated)).trans
      (equivariantSectionReindexLabels (restrictedPartitionBlockLabels partition selected saturated) _ _
        (restricted_partition_block_labels_commutes partition selected saturated)
        (fun block => PointedRegion (PartitionBlock partition.val block.val))
        (restrictedSectionStep (equivariantPartitionBlockPermutation partition)
          (equivariantPartitionBlockSelection partition selected saturated)
          (fun block => PointedRegion (PartitionBlock partition.val block))
          (equivariantPartitionRegionStep vertices partition))).symm

theorem complementPartitionSaturated (partition : Setoid V) (selected : V → Prop)
    (saturated : PartitionSaturated partition selected) : PartitionSaturated partition (fun v => ¬ selected v) :=
  fun a b same => ⟨fun missing member => missing ((saturated a b same).mpr member),
    fun missing member => missing ((saturated a b same).mp member)⟩

theorem equivariant_partition_block_selection_complement {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) :
    equivariantPartitionBlockSelection partition (complementInvariantPredicate permutation selected)
      (complementPartitionSaturated partition.val selected.val saturated) =
    complementInvariantPredicate (equivariantPartitionBlockPermutation partition)
      (equivariantPartitionBlockSelection partition selected saturated) := by
  apply Subtype.ext
  funext block
  apply propext
  induction block using Quotient.inductionOn with
  | h v => exact Iff.rfl

noncomputable def restrictedPartitionRegionSplitLabels (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val) :
    LabelIso (EquivariantPartitionRegionFamily vertices partition)
      (EquivariantPartitionRegionFamily (subtypeListing vertices selected.val)
        (equivariantPartitionRestriction partition selected) ×
      EquivariantPartitionRegionFamily (subtypeListing vertices (fun v => ¬ selected.val v))
        (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))) := by
  let blockSelection := equivariantPartitionBlockSelection partition selected saturated
  let split := equivariantSectionSplitLabels (equivariantPartitionBlockPermutation partition) blockSelection
    (fun block => PointedRegion (PartitionBlock partition.val block))
    (equivariantPartitionRegionStep vertices partition)
  let left := (restrictedPartitionRegionFamilyLabels vertices partition selected saturated).symm
  have right : LabelIso
      (EquivariantSection
        (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
          (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) blockSelection))
        (fun block => PointedRegion (PartitionBlock partition.val block.val))
        (restrictedSectionStep (equivariantPartitionBlockPermutation partition)
          (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) blockSelection)
          (fun block => PointedRegion (PartitionBlock partition.val block))
          (equivariantPartitionRegionStep vertices partition)))
      (EquivariantPartitionRegionFamily (subtypeListing vertices (fun v => ¬ selected.val v))
        (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))) := by
    have labels := (restrictedPartitionRegionFamilyLabels vertices partition
      (complementInvariantPredicate permutation selected)
      (complementPartitionSaturated partition.val selected.val saturated)).symm
    unfold SelectedPartitionRegionFamily at labels
    rw [equivariant_partition_block_selection_complement] at labels
    exact labels
  exact split.trans {
    forward := fun pair => (left.forward pair.fst, right.forward pair.snd)
    backward := fun pair => (left.backward pair.fst, right.backward pair.snd)
    left_inverse := fun pair => Prod.ext (left.left_inverse pair.fst) (right.left_inverse pair.snd)
    right_inverse := fun pair => Prod.ext (left.right_inverse pair.fst) (right.right_inverse pair.snd) }

theorem equivariant_partition_region_restriction_count (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val) :
    finiteCardinality ⟨equivariantPartitionRegionFamilyListing vertices partition⟩ =
      finiteCardinality ⟨equivariantPartitionRegionFamilyListing (subtypeListing vertices selected.val)
        (equivariantPartitionRestriction partition selected)⟩ *
      finiteCardinality ⟨equivariantPartitionRegionFamilyListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))⟩ := by
  let left := equivariantPartitionRegionFamilyListing (subtypeListing vertices selected.val)
    (equivariantPartitionRestriction partition selected)
  let right := equivariantPartitionRegionFamilyListing (subtypeListing vertices (fun v => ¬ selected.val v))
    (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))
  let labels := restrictedPartitionRegionSplitLabels vertices partition selected saturated
  exact (cardinality_bijection ⟨equivariantPartitionRegionFamilyListing vertices partition⟩
    ⟨productListing left right⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (cardinality_product ⟨left⟩ ⟨right⟩ ⟨productListing left right⟩)

end ReducibleFlow.Formal

