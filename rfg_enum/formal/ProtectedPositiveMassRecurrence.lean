module
public import ProtectedCanonicalMassRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem protected_block_kernel_zero (vertices : FiniteListing V) (mass : V → Nat) (h : Nat) (positive : 0 < h) :
    protectedBlockMassKernel vertices mass h 0 = 0 := by
  unfold protectedBlockMassKernel
  have zero : ((predicateListing vertices.elements vertices.complete).elements.map (fun allowed =>
      if h + ((subtypeListing vertices allowed).elements.map (fun v => mass v.val)).sum = 0 then
        AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
          (protectedBlockTreeFactor vertices mass h allowed : Int) else 0)).sum =
      ((predicateListing vertices.elements vertices.complete).elements.map (fun _ => (0 : Int))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro allowed _
    exact if_neg (by omega)
  exact zero.trans (sum_map_zero_integer _)

theorem protected_local_kernel_zero (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (positive : ∀ v, 0 < mass v) (a b : V) (block : Quotient partition)
    (different : Quotient.mk partition a ≠ Quotient.mk partition b) :
    protectedLocalBlockKernel vertices partition mass a b block 0 = 0 := by
  by_cases first : block = Quotient.mk partition a
  · subst block
    rw [protected_local_first_kernel vertices partition mass a b 0 different]
    exact protected_block_kernel_zero _ _ _ (positive a)
  · by_cases second : block = Quotient.mk partition b
    · subst block
      rw [protected_local_second_kernel vertices partition mass a b 0 different]
      exact protected_block_kernel_zero _ _ _ (positive b)
    · rw [protected_local_ordinary_kernel vertices partition mass a b block 0 first second]
      exact block_mass_kernel_zero _ _ (fun v => positive v.val)

theorem protected_local_conflicting_factor (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) (different : a ≠ b) (same : Quotient.mk partition a = Quotient.mk partition b)
    (allowed : PartitionBlock partition (Quotient.mk partition a) → Prop) :
    protectedLocalUnsignedFactor vertices partition mass a b (Quotient.mk partition a) allowed = 0 := by
  unfold protectedLocalUnsignedFactor
  rw [finite_listing_empty (protectedLocalRootListing vertices partition a b (Quotient.mk partition a) allowed)
    (fun v => different ((v.property.2.1 rfl).symm.trans (v.property.2.2 same)))]
  rfl

theorem protected_local_conflicting_kernel (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) (different : a ≠ b) (same : Quotient.mk partition a = Quotient.mk partition b) (t : Nat) :
    protectedLocalBlockKernel vertices partition mass a b (Quotient.mk partition a) t = 0 := by
  unfold protectedLocalBlockKernel protectedLocalSignedFactor
  have zero : ((predicateListing (partitionBlockListing vertices partition (Quotient.mk partition a)).elements
      (partitionBlockListing vertices partition (Quotient.mk partition a)).complete).elements.map (fun allowed =>
        if retainedBlockTotalMass (partitionBlockListing vertices partition (Quotient.mk partition a))
          (fun v => mass v.val) allowed = t then
          AlternatingSign ((partitionBlockListing vertices partition (Quotient.mk partition a)).elements.length -
            selectionSize (partitionBlockListing vertices partition (Quotient.mk partition a)).elements allowed) *
              (protectedLocalUnsignedFactor vertices partition mass a b (Quotient.mk partition a) allowed : Int) else 0)).sum =
      ((predicateListing (partitionBlockListing vertices partition (Quotient.mk partition a)).elements
        (partitionBlockListing vertices partition (Quotient.mk partition a)).complete).elements.map (fun _ => (0 : Int))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro allowed _
    rw [protected_local_conflicting_factor vertices partition mass a b different same allowed]
    simp only [Int.natCast_zero, Int.mul_zero, ite_self]
  exact zero.trans (sum_map_zero_integer _)

theorem protected_partition_merged_coefficient_zero (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) (different : a ≠ b) (same : Quotient.mk partition a = Quotient.mk partition b)
    (vector : PartitionMassVector vertices partition mass) :
    protectedPartitionKernelCoefficient vertices partition mass a b vector = 0 := by
  apply list_product_zero_member_integer
  exact List.mem_map.mpr ⟨Quotient.mk partition a, (quotientListing vertices partition).complete _,
    protected_local_conflicting_kernel vertices partition mass a b different same _⟩

noncomputable def protectedPartitionKernelTerm (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) (vector : PartitionMassVector vertices partition mass) : Int :=
  protectedPartitionKernelCoefficient vertices partition mass a b vector *
    (protectedPartitionVectorMass vertices partition mass a b vector : Int)

theorem protected_partition_nonpositive_term_zero (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (positive : ∀ v, 0 < mass v) (a b : V)
    (different : Quotient.mk partition a ≠ Quotient.mk partition b) (vector : PartitionMassVector vertices partition mass)
    (nonpositive : ¬ ∀ block, 0 < (vector block).val) :
    protectedPartitionKernelTerm vertices partition mass a b vector = 0 := by
  have missing : ∃ block, (vector block).val = 0 := Classical.byContradiction (fun absent =>
    nonpositive (fun block => by
      have nonzero : (vector block).val ≠ 0 := fun zero => absent ⟨block, zero⟩
      omega))
  obtain ⟨block, zero⟩ := missing
  have coefficient : protectedPartitionKernelCoefficient vertices partition mass a b vector = 0 := by
    apply list_product_zero_member_integer
    exact List.mem_map.mpr ⟨block, (quotientListing vertices partition).complete block, by
      rw [zero]
      exact protected_local_kernel_zero vertices partition mass positive a b block different⟩
  unfold protectedPartitionKernelTerm
  rw [coefficient, Int.zero_mul]

theorem protected_partition_positive_sum (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (positive : ∀ v, 0 < mass v) (a b : V)
    (different : Quotient.mk partition a ≠ Quotient.mk partition b) :
    ((partitionMassVectorListing vertices partition mass).elements.map
      (protectedPartitionKernelTerm vertices partition mass a b)).sum =
      ((positivePartitionMassVectorListing vertices partition mass).elements.map (fun vector =>
        protectedPartitionKernelTerm vertices partition mass a b vector.val)).sum := by
  have filtered := weighted_subtype_sum_integer (partitionMassVectorListing vertices partition mass)
    (fun vector => ∀ block, 0 < (vector block).val) (protectedPartitionKernelTerm vertices partition mass a b)
  refine Eq.trans ?_ filtered.symm
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  by_cases valid : ∀ block, 0 < (vector block).val
  · rw [if_pos valid]
  · rw [if_neg valid, protected_partition_nonpositive_term_zero vertices partition mass positive a b different vector valid]

abbrev ProperProtectedMassPartition (vertices : FiniteListing V) (a b : V) :=
  {partition : Setoid V // Quotient.mk partition a ≠ Quotient.mk partition b ∧
    (quotientListing vertices partition).elements.length < vertices.elements.length}

noncomputable def properProtectedMassPartitionListing (vertices : FiniteListing V) (a b : V) :
    FiniteListing (ProperProtectedMassPartition vertices a b) :=
  subtypeListing (unrootedPartitionListing vertices) _

theorem protected_nonproper_partition_sum_zero (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) (different : a ≠ b)
    (nonproper : ¬ (Quotient.mk partition a ≠ Quotient.mk partition b ∧
      (quotientListing vertices partition).elements.length < vertices.elements.length)) :
    partitionSieveSign vertices partition *
      ((partitionMassVectorListing vertices partition mass).elements.map
        (protectedPartitionKernelTerm vertices partition mass a b)).sum = 0 := by
  by_cases separated : Quotient.mk partition a ≠ Quotient.mk partition b
  · have upper := partition_block_count_bound vertices partition
    have equal : (quotientListing vertices partition).elements.length = vertices.elements.length := by
      have notSmaller : ¬ (quotientListing vertices partition).elements.length < vertices.elements.length :=
        fun smaller => nonproper ⟨separated, smaller⟩
      omega
    unfold partitionSieveSign
    rw [if_pos equal, Int.zero_mul]
  · have same : Quotient.mk partition a = Quotient.mk partition b := Classical.byContradiction separated
    have zero : ((partitionMassVectorListing vertices partition mass).elements.map
        (protectedPartitionKernelTerm vertices partition mass a b)).sum = 0 := by
      have terms : ((partitionMassVectorListing vertices partition mass).elements.map
          (protectedPartitionKernelTerm vertices partition mass a b)).sum =
          ((partitionMassVectorListing vertices partition mass).elements.map (fun _ => (0 : Int))).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro vector _
        unfold protectedPartitionKernelTerm
        rw [protected_partition_merged_coefficient_zero vertices partition mass a b different same vector, Int.zero_mul]
      exact terms.trans (sum_map_zero_integer _)
    rw [zero, Int.mul_zero]

/-- All recursive states have distinct protected blocks, fewer vertices,
and positive masses. The kernels are derived from graph families and the
quotient values are the actual canonical two-header graph counts. -/
theorem two_header_proper_positive_mass_recurrence (vertices : FiniteListing V) (mass : V → Nat)
    (positive : ∀ v, 0 < mass v) (a b : V) (different : a ≠ b) :
    (twoHeaderGraphMass vertices (fun v => 2 ^ mass v - 1) a b : Int) =
      (twoRootTerminalMass vertices (fun v => 2 ^ mass v - 1) a b : Int) +
        ((properProtectedMassPartitionListing vertices a b).elements.map (fun partition =>
          AlternatingSign (vertices.elements.length - (quotientListing vertices partition.val).elements.length + 1) *
            ((positivePartitionMassVectorListing vertices partition.val mass).elements.map (fun vector =>
              protectedPartitionKernelCoefficient vertices partition.val mass a b vector.val *
                (canonicalTwoHeaderMass (vector.val (Quotient.mk partition.val a)).val
                  (vector.val (Quotient.mk partition.val b)).val
                  ((ordinaryTwoMarkListing (quotientListing vertices partition.val)
                    (Quotient.mk partition.val a) (Quotient.mk partition.val b)).elements.map
                      (fun block => (vector.val block.val).val)) : Int))).sum)).sum := by
  rw [two_header_canonical_inverse_mass_recurrence vertices mass a b different]
  apply congrArg (fun n => (twoRootTerminalMass vertices (fun v => 2 ^ mass v - 1) a b : Int) + n)
  let weight : Setoid V → Int := fun partition => partitionSieveSign vertices partition *
    ((partitionMassVectorListing vertices partition mass).elements.map
      (protectedPartitionKernelTerm vertices partition mass a b)).sum
  have filtered := weighted_subtype_sum_integer (unrootedPartitionListing vertices)
    (fun partition => Quotient.mk partition a ≠ Quotient.mk partition b ∧
      (quotientListing vertices partition).elements.length < vertices.elements.length) weight
  have restricted : ((unrootedPartitionListing vertices).elements.map weight).sum =
      ((properProtectedMassPartitionListing vertices a b).elements.map (fun partition => weight partition.val)).sum := by
    refine Eq.trans ?_ filtered.symm
    apply congrArg List.sum
    apply List.map_congr_left
    intro partition _
    by_cases proper : Quotient.mk partition a ≠ Quotient.mk partition b ∧
        (quotientListing vertices partition).elements.length < vertices.elements.length
    · rw [if_pos proper]
    · rw [if_neg proper]
      exact protected_nonproper_partition_sum_zero vertices partition mass a b different proper
  refine restricted.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  unfold weight partitionSieveSign
  rw [if_neg (Nat.ne_of_lt partition.property.2),
    protected_partition_positive_sum vertices partition.val mass positive a b partition.property.1]
  apply congrArg (fun n => AlternatingSign (vertices.elements.length -
    (quotientListing vertices partition.val).elements.length + 1) * n)
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  unfold protectedPartitionKernelTerm
  rw [protected_partition_vector_canonical vertices partition.val mass a b vector.val partition.property.1]

theorem protected_recursive_state_smaller (vertices : FiniteListing V) (a b : V)
    (partition : ProperProtectedMassPartition vertices a b) :
    2 + (ordinaryTwoMarkListing (quotientListing vertices partition.val)
      (Quotient.mk partition.val a) (Quotient.mk partition.val b)).elements.length < vertices.elements.length := by
  have size := two_header_marked_size (quotientListing vertices partition.val)
    (Quotient.mk partition.val a) (Quotient.mk partition.val b) partition.property.1
  exact size ▸ partition.property.2

theorem protected_recursive_state_total_bound (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) (vector : PartitionMassVector vertices partition mass)
    (different : Quotient.mk partition a ≠ Quotient.mk partition b) :
    (vector (Quotient.mk partition a)).val + (vector (Quotient.mk partition b)).val +
      ((ordinaryTwoMarkListing (quotientListing vertices partition)
        (Quotient.mk partition a) (Quotient.mk partition b)).elements.map (fun block => (vector block.val).val)).sum ≤
          (vertices.elements.map mass).sum := by
  have total := two_header_marked_mass_total (quotientListing vertices partition) (fun block => (vector block).val)
    (Quotient.mk partition a) (Quotient.mk partition b) different
  rw [← total, partition_vertex_sum vertices partition mass]
  apply sum_map_weight_le
  intro block _
  have bound := (vector block).isLt
  omega

end ReducibleFlow.Formal

