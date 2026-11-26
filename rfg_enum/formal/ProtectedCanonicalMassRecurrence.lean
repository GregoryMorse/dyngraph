module
public import ProtectedLocalBlockKernels
public import PositiveMassRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def protectedPartitionVectorMass (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) (vector : PartitionMassVector vertices partition mass) : Nat :=
  twoHeaderGraphMass (quotientListing vertices partition) (fun block => 2 ^ (vector block).val - 1)
    (Quotient.mk partition a) (Quotient.mk partition b)

noncomputable def protectedPartitionKernelCoefficient (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) (vector : PartitionMassVector vertices partition mass) : Int :=
  ((quotientListing vertices partition).elements.map (fun block =>
    protectedLocalBlockKernel vertices partition mass a b block (vector block).val)).prod

theorem protected_partition_quotient_mass_vector (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) (a b : V) :
    protectedPartitionQuotientMass vertices partition mass allowed a b =
      protectedPartitionVectorMass vertices partition mass a b
        (retainedSystemMassVector vertices partition mass (globalRetainedToBlocks partition allowed)) := by
  apply two_header_mass_relabel (quotientListing vertices partition) (quotientListing vertices partition)
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩ rfl rfl
  intro block
  exact congrArg (fun total => 2 ^ total - 1)
    (partition_local_retained_mass vertices partition mass allowed block).symm

theorem protected_partition_signed_factor_product (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) (a b : V) :
    AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
      ((((quotientListing vertices partition).elements.map
        (protectedPartitionUnsignedBlockFactor vertices partition mass allowed a b)).prod : Nat) : Int) =
      ((quotientListing vertices partition).elements.map (fun block =>
        protectedLocalSignedFactor vertices partition mass a b block
          (globalRetainedToBlocks partition allowed block))).prod := by
  rw [partition_retained_sign_product vertices partition allowed,
    ← product_map_nat_cast, ← product_map_mul_integer]
  apply congrArg List.prod
  apply List.map_congr_left
  intro block _
  rw [protected_partition_unsigned_factor_local vertices partition mass allowed a b block]
  rfl

theorem protected_partition_subset_sum_local (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) :
    ((predicateListing vertices.elements vertices.complete).elements.map (fun allowed =>
      AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
        (((((quotientListing vertices partition).elements.map
          (protectedPartitionUnsignedBlockFactor vertices partition mass allowed a b)).prod) *
            protectedPartitionQuotientMass vertices partition mass allowed a b : Nat) : Int))).sum =
      ((partitionRetainedSystemListing vertices partition).elements.map (fun system =>
        ((quotientListing vertices partition).elements.map (fun block =>
          protectedLocalSignedFactor vertices partition mass a b block (system block))).prod *
            (protectedPartitionVectorMass vertices partition mass a b
              (retainedSystemMassVector vertices partition mass system) : Int))).sum := by
  let weight : (V → Prop) → Int := fun allowed =>
    AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
      (((((quotientListing vertices partition).elements.map
        (protectedPartitionUnsignedBlockFactor vertices partition mass allowed a b)).prod) *
          protectedPartitionQuotientMass vertices partition mass allowed a b : Nat) : Int)
  have transported := partition_retained_system_sum vertices partition weight
  refine transported.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro system _
  unfold weight
  rw [Int.natCast_mul, ← Int.mul_assoc,
    protected_partition_signed_factor_product vertices partition mass (blockRetainedToGlobal partition system) a b,
    protected_partition_quotient_mass_vector vertices partition mass (blockRetainedToGlobal partition system) a b,
    global_retained_block_inverse partition system]

theorem protected_local_mass_tag_kernel (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) (block : Quotient partition)
    (tag : Fin (((partitionBlockListing vertices partition block).elements.map (fun v => mass v.val)).sum + 1)) :
    ((predicateListing (partitionBlockListing vertices partition block).elements
      (partitionBlockListing vertices partition block).complete).elements.map (fun allowed =>
        if blockMassTag (partitionBlockListing vertices partition block) (fun v => mass v.val) allowed = tag then
          protectedLocalSignedFactor vertices partition mass a b block allowed else 0)).sum =
      protectedLocalBlockKernel vertices partition mass a b block tag.val := by
  unfold protectedLocalBlockKernel
  apply congrArg List.sum
  apply List.map_congr_left
  intro allowed _
  have same : blockMassTag (partitionBlockListing vertices partition block) (fun v => mass v.val) allowed = tag ↔
      retainedBlockTotalMass (partitionBlockListing vertices partition block) (fun v => mass v.val) allowed = tag.val :=
    ⟨fun equal => congrArg Fin.val equal, fun equal => Fin.ext equal⟩
  by_cases eqTag : blockMassTag (partitionBlockListing vertices partition block) (fun v => mass v.val) allowed = tag
  · rw [if_pos eqTag, if_pos (same.mp eqTag)]
  · rw [if_neg eqTag, if_neg (fun equal => eqTag (same.mpr equal))]

theorem protected_partition_block_mass_kernel_sum (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) :
    ((partitionRetainedSystemListing vertices partition).elements.map (fun system =>
      ((quotientListing vertices partition).elements.map (fun block =>
        protectedLocalSignedFactor vertices partition mass a b block (system block))).prod *
          (protectedPartitionVectorMass vertices partition mass a b
            (retainedSystemMassVector vertices partition mass system) : Int))).sum =
      ((partitionMassVectorListing vertices partition mass).elements.map (fun vector =>
        protectedPartitionKernelCoefficient vertices partition mass a b vector *
          (protectedPartitionVectorMass vertices partition mass a b vector : Int))).sum := by
  have grouped := weighted_pi_tag_grouping_integer (quotientListing vertices partition)
    (fun block => predicateListing (partitionBlockListing vertices partition block).elements
      (partitionBlockListing vertices partition block).complete)
    (fun block => finListing (((partitionBlockListing vertices partition block).elements.map (fun v => mass v.val)).sum + 1))
    (fun block => blockMassTag (partitionBlockListing vertices partition block) (fun v => mass v.val))
    (fun block => protectedLocalSignedFactor vertices partition mass a b block)
    (fun vector => (protectedPartitionVectorMass vertices partition mass a b vector : Int))
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  apply congrArg (fun n => n * (protectedPartitionVectorMass vertices partition mass a b vector : Int))
  apply congrArg List.prod
  apply List.map_congr_left
  intro block _
  refine Eq.trans ?_ (protected_local_mass_tag_kernel vertices partition mass a b block (vector block))
  apply congrArg List.sum
  apply List.map_congr_left
  intro allowed _
  by_cases same : blockMassTag (partitionBlockListing vertices partition block) (fun v => mass v.val) allowed = vector block
  · simp only [if_pos same]
  · simp only [if_neg same]

theorem protected_partition_vector_canonical (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) (vector : PartitionMassVector vertices partition mass)
    (different : Quotient.mk partition a ≠ Quotient.mk partition b) :
    protectedPartitionVectorMass vertices partition mass a b vector =
      canonicalTwoHeaderMass (vector (Quotient.mk partition a)).val (vector (Quotient.mk partition b)).val
        ((ordinaryTwoMarkListing (quotientListing vertices partition)
          (Quotient.mk partition a) (Quotient.mk partition b)).elements.map (fun block => (vector block.val).val)) :=
  arbitrary_two_header_canonical_state (quotientListing vertices partition) (fun block => (vector block).val) _ _ different

/-- The actual weighted two-header graph family satisfies the product-
kernel inverse-contraction recurrence. The two marked kernels have fixed
roots; every other kernel includes the ordinary root-choice sum. -/
theorem two_header_canonical_inverse_mass_recurrence (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (different : a ≠ b) :
    (twoHeaderGraphMass vertices (fun v => 2 ^ mass v - 1) a b : Int) =
      (twoRootTerminalMass vertices (fun v => 2 ^ mass v - 1) a b : Int) +
        ((unrootedPartitionListing vertices).elements.map (fun partition =>
          partitionSieveSign vertices partition *
            ((partitionMassVectorListing vertices partition mass).elements.map (fun vector =>
              protectedPartitionKernelCoefficient vertices partition mass a b vector *
                (protectedPartitionVectorMass vertices partition mass a b vector : Int))).sum)).sum := by
  rw [two_header_mass_unsigned_block_expansion vertices mass a b different]
  apply congrArg (fun n => (twoRootTerminalMass vertices (fun v => 2 ^ mass v - 1) a b : Int) + n)
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  apply congrArg (fun n => partitionSieveSign vertices partition * n)
  exact (protected_partition_subset_sum_local vertices partition mass a b).trans
    (protected_partition_block_mass_kernel_sum vertices partition mass a b)

end ReducibleFlow.Formal

