module
public import EquivariantInventoryTables

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w} {A : Type u}

theorem set_partition_block_representative_exists (partition : Setoid V) (block : Quotient partition) :
    ∃ v, Quotient.mk partition v = block := by
  induction block using Quotient.inductionOn with
  | h v => exact ⟨v, rfl⟩

noncomputable def setPartitionBlockRepresentative (partition : Setoid V) (block : Quotient partition) : V :=
  Classical.choose (set_partition_block_representative_exists partition block)

theorem set_partition_block_representative_member (partition : Setoid V) (block : Quotient partition) :
    Quotient.mk partition (setPartitionBlockRepresentative partition block) = block :=
  Classical.choose_spec (set_partition_block_representative_exists partition block)

theorem set_partition_block_listing_bound (vertices : FiniteListing V) (partition : Setoid V) :
    (quotientListing vertices partition).elements.length ≤ vertices.elements.length := by
  have injected := cardinality_injection ⟨quotientListing vertices partition⟩ ⟨vertices⟩
    (setPartitionBlockRepresentative partition) (fun first second same =>
      (set_partition_block_representative_member partition first).symm.trans
        ((congrArg (Quotient.mk partition) same).trans (set_partition_block_representative_member partition second)))
  rw [cardinality_from_listing, cardinality_from_listing] at injected
  exact injected

theorem exact_permutation_period_unique (permutation : LabelIso V V) (v : V) (first second : Nat)
    (firstExact : ExactPermutationPeriod permutation v first)
    (secondExact : ExactPermutationPeriod permutation v second) : first = second := by
  have notFirstBefore : ¬ first < second := fun before => secondExact.2.2 first firstExact.1 before firstExact.2.1
  have notSecondBefore : ¬ second < first := fun before => firstExact.2.2 second secondExact.1 before secondExact.2.1
  omega

theorem partition_block_period_bounded (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (anchor : V) :
    ∃ length : Fin vertices.elements.length, ExactPermutationPeriod (equivariantPartitionBlockPermutation partition)
      (Quotient.mk partition.val anchor) (length.val + 1) := by
  obtain ⟨period, bounded, exactReturn⟩ := finite_permutation_exact_period (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition) (Quotient.mk partition.val anchor)
  obtain ⟨length, equal⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt exactReturn.1)
  have vertexBound := set_partition_block_listing_bound vertices partition.val
  refine ⟨⟨length, by omega⟩, ?_⟩
  rw [equal] at exactReturn
  exact exactReturn

theorem sigma_subtype_components_ext (predicate : I → A → Prop)
    {first second : Sigma (fun i => {a // predicate i a})}
    (indices : first.fst = second.fst) (values : first.snd.val = second.snd.val) : first = second := by
  rcases first with ⟨i, ⟨a, firstValid⟩⟩
  rcases second with ⟨j, ⟨b, secondValid⟩⟩
  change i = j at indices
  change a = b at values
  cases indices
  cases values
  rfl

abbrev SingleBlockOrbitPartition (permutation : LabelIso V V) (anchor : V) :=
  {partition : EquivariantSetPartition permutation // PartitionSingleBlockOrbit partition anchor}

abbrev PeriodIndexedBlockPartition (vertices : FiniteListing V) (permutation : LabelIso V V) (anchor : V) :=
  Sigma (fun length : Fin vertices.elements.length => ExactSingleBlockOrbitPartition permutation length.val anchor)

noncomputable def periodIndexedBlockPartitionListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) : FiniteListing (PeriodIndexedBlockPartition vertices permutation anchor) :=
  sigmaListing (finListing vertices.elements.length)
    (fun length => exactSingleBlockOrbitListing vertices permutation length.val anchor)

noncomputable def singleBlockOrbitPeriodSplit (vertices : FiniteListing V) (permutation : LabelIso V V)
    (anchor : V) (partition : SingleBlockOrbitPartition permutation anchor) :
    PeriodIndexedBlockPartition vertices permutation anchor :=
  ⟨Classical.choose (partition_block_period_bounded vertices partition.val anchor),
    ⟨partition.val, partition.property, Classical.choose_spec (partition_block_period_bounded vertices partition.val anchor)⟩⟩

def singleBlockOrbitPeriodJoin (vertices : FiniteListing V) (permutation : LabelIso V V)
    (anchor : V) (data : PeriodIndexedBlockPartition vertices permutation anchor) :
    SingleBlockOrbitPartition permutation anchor := ⟨data.snd.val, data.snd.property.1⟩

theorem single_block_orbit_period_join_split (vertices : FiniteListing V) (permutation : LabelIso V V)
    (anchor : V) (partition : SingleBlockOrbitPartition permutation anchor) :
    singleBlockOrbitPeriodJoin vertices permutation anchor (singleBlockOrbitPeriodSplit vertices permutation anchor partition) = partition :=
  Subtype.ext rfl

theorem single_block_orbit_period_split_join (vertices : FiniteListing V) (permutation : LabelIso V V)
    (anchor : V) (data : PeriodIndexedBlockPartition vertices permutation anchor) :
    singleBlockOrbitPeriodSplit vertices permutation anchor (singleBlockOrbitPeriodJoin vertices permutation anchor data) = data := by
  apply sigma_subtype_components_ext
    (fun length : Fin vertices.elements.length => fun partition : EquivariantSetPartition permutation =>
      PartitionSingleBlockOrbit partition anchor ∧ ExactPermutationPeriod (equivariantPartitionBlockPermutation partition)
        (Quotient.mk partition.val anchor) (length.val + 1))
  · apply Fin.ext
    apply Nat.add_right_cancel
    exact exact_permutation_period_unique (equivariantPartitionBlockPermutation data.snd.val)
      (Quotient.mk data.snd.val.val anchor) _ _
      (Classical.choose_spec (partition_block_period_bounded vertices data.snd.val anchor)) data.snd.property.2
  · rfl

noncomputable def singleBlockOrbitPeriodLabels (vertices : FiniteListing V) (permutation : LabelIso V V)
    (anchor : V) : LabelIso (SingleBlockOrbitPartition permutation anchor)
      (PeriodIndexedBlockPartition vertices permutation anchor) where
  forward := singleBlockOrbitPeriodSplit vertices permutation anchor
  backward := singleBlockOrbitPeriodJoin vertices permutation anchor
  left_inverse := single_block_orbit_period_join_split vertices permutation anchor
  right_inverse := single_block_orbit_period_split_join vertices permutation anchor

theorem single_block_orbit_period_weighted_sum (vertices : FiniteListing V) (permutation : LabelIso V V)
    (anchor : V) (weight : EquivariantSetPartition permutation → Nat) :
    ((subtypeListing (equivariantSetPartitionListing vertices permutation)
      (fun partition => PartitionSingleBlockOrbit partition anchor)).elements.map (fun partition => weight partition.val)).sum =
      ((finListing vertices.elements.length).elements.map (fun length =>
        ((exactSingleBlockOrbitListing vertices permutation length.val anchor).elements.map
          (fun partition => weight partition.val)).sum)).sum := by
  let labels := singleBlockOrbitPeriodLabels vertices permutation anchor
  exact (weighted_sum_relabel (subtypeListing (equivariantSetPartitionListing vertices permutation) _)
    (periodIndexedBlockPartitionListing vertices permutation anchor) labels (fun partition => weight partition.val)
    (fun data => weight data.snd.val) (fun _ => rfl)).trans
      (weighted_sigma_sum (finListing vertices.elements.length)
        (fun length => exactSingleBlockOrbitListing vertices permutation length.val anchor) (fun data => weight data.snd.val))

end ReducibleFlow.Formal

