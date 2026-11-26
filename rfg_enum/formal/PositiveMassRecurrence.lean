module
public import SortedMassStates

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def arbitraryPartitionRoots (partition : Setoid V) : UnrootedPartitionRoots partition :=
  blockSystemToRoots partition (fun block =>
    ⟨Classical.choose (Quotient.exists_rep block), Classical.choose_spec (Quotient.exists_rep block)⟩)

theorem partition_block_count_bound (vertices : FiniteListing V) (partition : Setoid V) :
    (quotientListing vertices partition).elements.length ≤ vertices.elements.length := by
  have split := forest_root_count_split vertices (fun v => v ≠ (arbitraryPartitionRoots partition).val v)
  rw [chosen_partition_root_count vertices partition (arbitraryPartitionRoots partition)] at split
  omega

theorem partition_block_count_positive (vertices : FiniteListing V) (partition : Setoid V) (base : V) :
    1 ≤ (quotientListing vertices partition).elements.length :=
  finite_listing_positive (quotientListing vertices partition) (Quotient.mk partition base)

abbrev ProperMassPartition (vertices : FiniteListing V) :=
  {partition : Setoid V // 1 ≤ (quotientListing vertices partition).elements.length ∧
    (quotientListing vertices partition).elements.length < vertices.elements.length}

noncomputable def properMassPartitionListing (vertices : FiniteListing V) :
    FiniteListing (ProperMassPartition vertices) :=
  subtypeListing (unrootedPartitionListing vertices) _

abbrev PositivePartitionMassVector (vertices : FiniteListing V) (partition : Setoid V) (mass : V → Nat) :=
  {vector : PartitionMassVector vertices partition mass // ∀ block, 0 < (vector block).val}

noncomputable def positivePartitionMassVectorListing (vertices : FiniteListing V)
    (partition : Setoid V) (mass : V → Nat) :
    FiniteListing (PositivePartitionMassVector vertices partition mass) :=
  subtypeListing (partitionMassVectorListing vertices partition mass) _

noncomputable def partitionKernelCoefficient (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (vector : PartitionMassVector vertices partition mass) : Int :=
  ((quotientListing vertices partition).elements.map (fun block =>
    blockMassKernel (partitionBlockListing vertices partition block) (fun v => mass v.val)
      (vector block).val)).prod

noncomputable def partitionSortedMassState (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (vector : PartitionMassVector vertices partition mass) : List Nat :=
  sortedMassList ((quotientListing vertices partition).elements.map (fun block => (vector block).val))

noncomputable def partitionKernelTerm (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (vector : PartitionMassVector vertices partition mass) : Int :=
  partitionKernelCoefficient vertices partition mass vector *
    (listHeaderMass (partitionSortedMassState vertices partition mass vector) : Int)

theorem partition_kernel_nonpositive_zero (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (positive : ∀ v, 0 < mass v) (vector : PartitionMassVector vertices partition mass)
    (nonpositive : ¬ ∀ block, 0 < (vector block).val) :
    partitionKernelTerm vertices partition mass vector = 0 := by
  have missing : ∃ block, (vector block).val = 0 := Classical.byContradiction (fun absent =>
    nonpositive (fun block => by
      have nonzero : (vector block).val ≠ 0 := fun zero => absent ⟨block, zero⟩
      omega))
  obtain ⟨block, zero⟩ := missing
  have coefficient : partitionKernelCoefficient vertices partition mass vector = 0 := by
    apply list_product_zero_member_integer
    exact List.mem_map.mpr ⟨block, (quotientListing vertices partition).complete block, by
      rw [zero]
      exact block_mass_kernel_zero (partitionBlockListing vertices partition block)
        (fun v => mass v.val) (fun v => positive v.val)⟩
  unfold partitionKernelTerm
  rw [coefficient, Int.zero_mul]

theorem partition_kernel_positive_sum (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (positive : ∀ v, 0 < mass v) :
    ((partitionMassVectorListing vertices partition mass).elements.map
      (partitionKernelTerm vertices partition mass)).sum =
      ((positivePartitionMassVectorListing vertices partition mass).elements.map (fun vector =>
        partitionKernelTerm vertices partition mass vector.val)).sum := by
  have filtered := weighted_subtype_sum_integer (partitionMassVectorListing vertices partition mass)
    (fun vector => ∀ block, 0 < (vector block).val) (partitionKernelTerm vertices partition mass)
  refine Eq.trans ?_ filtered.symm
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  by_cases valid : ∀ block, 0 < (vector block).val
  · rw [if_pos valid]
  · rw [if_neg valid, partition_kernel_nonpositive_zero vertices partition mass positive vector valid]

theorem partition_kernel_canonical_sum (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) :
    ((partitionMassVectorListing vertices partition mass).elements.map (fun vector =>
      ((quotientListing vertices partition).elements.map (fun block =>
        blockMassKernel (partitionBlockListing vertices partition block) (fun v => mass v.val)
          (vector block).val)).prod *
        (partitionVectorHeaderMass vertices partition mass vector : Int))).sum =
      ((partitionMassVectorListing vertices partition mass).elements.map
        (partitionKernelTerm vertices partition mass)).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  rw [partition_vector_sorted_header_mass vertices partition mass vector]
  rfl

theorem proper_partition_sieve_sign (vertices : FiniteListing V) (partition : ProperMassPartition vertices) :
    partitionSieveSign vertices partition.val =
      AlternatingSign (vertices.elements.length - (quotientListing vertices partition.val).elements.length + 1) := by
  unfold partitionSieveSign
  rw [if_neg (Nat.ne_of_lt partition.property.2)]

theorem nonproper_partition_sieve_zero (vertices : FiniteListing V) (partition : Setoid V) (base : V)
    (nonproper : ¬ (1 ≤ (quotientListing vertices partition).elements.length ∧
      (quotientListing vertices partition).elements.length < vertices.elements.length)) :
    partitionSieveSign vertices partition = 0 := by
  have lower := partition_block_count_positive vertices partition base
  have upper := partition_block_count_bound vertices partition
  have equal : (quotientListing vertices partition).elements.length = vertices.elements.length := by omega
  unfold partitionSieveSign
  rw [if_pos equal]

/-- The manuscript recurrence, with proper unordered partitions and
positive block masses, now uses the actual sorted-list graph mass. -/
theorem positive_sorted_inverse_mass_recurrence (vertices : FiniteListing V) (base : V) (mass : V → Nat)
    (positive : ∀ v, 0 < mass v) (size : 2 ≤ vertices.elements.length) :
    (unpointedHeaderMass vertices (fun v => 2 ^ mass v - 1) : Int) =
      AlternatingSign (vertices.elements.length + 1) *
        ((Factorial (vertices.elements.length - 1) *
          (vertices.elements.map (fun v => 2 ^ mass v - 1)).prod : Nat) : Int) +
      ((properMassPartitionListing vertices).elements.map (fun partition =>
        AlternatingSign (vertices.elements.length -
          (quotientListing vertices partition.val).elements.length + 1) *
          ((positivePartitionMassVectorListing vertices partition.val mass).elements.map (fun vector =>
            partitionKernelTerm vertices partition.val mass vector.val)).sum)).sum := by
  rw [canonical_inverse_mass_recurrence vertices base mass size]
  apply congrArg (fun n => AlternatingSign (vertices.elements.length + 1) *
      ((Factorial (vertices.elements.length - 1) *
        (vertices.elements.map (fun v => 2 ^ mass v - 1)).prod : Nat) : Int) + n)
  have filtered := weighted_subtype_sum_integer (unrootedPartitionListing vertices)
    (fun partition => 1 ≤ (quotientListing vertices partition).elements.length ∧
      (quotientListing vertices partition).elements.length < vertices.elements.length)
    (fun partition => AlternatingSign (vertices.elements.length -
        (quotientListing vertices partition).elements.length + 1) *
      ((positivePartitionMassVectorListing vertices partition mass).elements.map (fun vector =>
        partitionKernelTerm vertices partition mass vector.val)).sum)
  refine Eq.trans ?_ filtered.symm
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  rw [partition_kernel_canonical_sum vertices partition mass,
    partition_kernel_positive_sum vertices partition mass positive]
  by_cases proper : 1 ≤ (quotientListing vertices partition).elements.length ∧
      (quotientListing vertices partition).elements.length < vertices.elements.length
  · rw [if_pos proper]
    have sign := proper_partition_sieve_sign vertices ⟨partition, proper⟩
    rw [sign]
  · rw [if_neg proper, nonproper_partition_sieve_zero vertices partition base proper, Int.zero_mul]

theorem recursive_sorted_state_smaller (vertices : FiniteListing V) (partition : ProperMassPartition vertices)
    (mass : V → Nat) (vector : PositivePartitionMassVector vertices partition.val mass) :
    (partitionSortedMassState vertices partition.val mass vector.val).length < vertices.elements.length := by
  unfold partitionSortedMassState
  rw [sorted_mass_list_length, List.length_map]
  exact partition.property.2

theorem recursive_sorted_state_total_bound (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (vector : PartitionMassVector vertices partition mass) :
    (partitionSortedMassState vertices partition mass vector).sum ≤ (vertices.elements.map mass).sum := by
  unfold partitionSortedMassState
  rw [sorted_mass_list_total, partition_vertex_sum vertices partition mass]
  apply sum_map_weight_le
  intro block _
  have bounded := (vector block).isLt
  omega

theorem recursive_sorted_state_positive (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (vector : PositivePartitionMassVector vertices partition mass) :
    ∀ t, t ∈ partitionSortedMassState vertices partition mass vector.val → 0 < t := by
  intro t member
  have original := (sorted_mass_list_permutation
    ((quotientListing vertices partition).elements.map (fun block => (vector.val block).val))).mem_iff.mp member
  obtain ⟨block, _, same⟩ := List.mem_map.mp original
  exact same ▸ vector.property block

end ReducibleFlow.Formal

