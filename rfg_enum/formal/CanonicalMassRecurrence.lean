module
public import WeightedPiTagGrouping

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem retained_block_mass_bound (vertices : FiniteListing V) (mass : V → Nat) (allowed : V → Prop) :
    retainedBlockTotalMass vertices mass allowed ≤ (vertices.elements.map mass).sum := by
  unfold retainedBlockTotalMass
  rw [weighted_subtype_sum]
  apply sum_map_weight_le
  intro v _
  by_cases retained : allowed v <;> simp only [retained, if_true, if_false, Nat.zero_le, Nat.le_refl]

theorem retained_nonempty_mass_positive (vertices : FiniteListing V) (mass : V → Nat)
    (positive : ∀ v, 0 < mass v) (allowed : V → Prop) (populated : ∃ v, allowed v) :
    0 < retainedBlockTotalMass vertices mass allowed := by
  obtain ⟨v, member⟩ := populated
  have bounded : mass v ≤ retainedBlockTotalMass vertices mass allowed :=
    nat_member_le_list_sum (List.mem_map.mpr
    ⟨(⟨v, member⟩ : {v : V // allowed v}), (subtypeListing vertices allowed).complete _, rfl⟩)
  exact Nat.lt_of_lt_of_le (positive v) bounded

theorem block_mass_kernel_zero (vertices : FiniteListing V) (mass : V → Nat)
    (positive : ∀ v, 0 < mass v) : blockMassKernel vertices mass 0 = 0 := by
  rw [block_mass_kernel_nonempty]
  have zero : ((nonemptyPredicateListing vertices).elements.map (fun allowed =>
      if retainedBlockTotalMass vertices mass allowed.val = 0 then
        blockSignedMassFactor vertices mass allowed.val else 0)).sum =
      ((nonemptyPredicateListing vertices).elements.map (fun _ => (0 : Int))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro allowed _
    exact if_neg (Nat.ne_of_gt (retained_nonempty_mass_positive vertices mass positive allowed.val allowed.property))
  exact zero.trans (sum_map_zero_integer _)

theorem block_mass_kernel_above_total (vertices : FiniteListing V) (mass : V → Nat) (t : Nat)
    (above : (vertices.elements.map mass).sum < t) : blockMassKernel vertices mass t = 0 := by
  unfold blockMassKernel
  have zero : ((predicateListing vertices.elements vertices.complete).elements.map (fun allowed =>
      if retainedBlockTotalMass vertices mass allowed = t then blockSignedMassFactor vertices mass allowed else 0)).sum =
      ((predicateListing vertices.elements vertices.complete).elements.map (fun _ => (0 : Int))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro allowed _
    have bounded := retained_block_mass_bound vertices mass allowed
    exact if_neg (by omega)
  exact zero.trans (sum_map_zero_integer _)

noncomputable def blockMassTag (vertices : FiniteListing V) (mass : V → Nat) (allowed : V → Prop) :
    Fin ((vertices.elements.map mass).sum + 1) :=
  ⟨retainedBlockTotalMass vertices mass allowed, Nat.lt_succ_of_le (retained_block_mass_bound vertices mass allowed)⟩

abbrev PartitionMassVector (vertices : FiniteListing V) (partition : Setoid V) (mass : V → Nat) :=
  ∀ block : Quotient partition,
    Fin (((partitionBlockListing vertices partition block).elements.map (fun v => mass v.val)).sum + 1)

noncomputable def partitionMassVectorListing (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) : FiniteListing (PartitionMassVector vertices partition mass) :=
  generalPiListing (quotientListing vertices partition) (fun block =>
    finListing (((partitionBlockListing vertices partition block).elements.map (fun v => mass v.val)).sum + 1))

noncomputable def retainedSystemMassVector (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (system : PartitionRetainedSystem partition) :
    PartitionMassVector vertices partition mass :=
  fun block => blockMassTag (partitionBlockListing vertices partition block) (fun v => mass v.val) (system block)

noncomputable def partitionVectorHeaderMass (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (vector : PartitionMassVector vertices partition mass) : Nat :=
  unpointedHeaderMass (quotientListing vertices partition) (fun block => 2 ^ (vector block).val - 1)

theorem partition_quotient_mass_vector (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) :
    partitionQuotientMass vertices partition mass allowed =
      partitionVectorHeaderMass vertices partition mass
        (retainedSystemMassVector vertices partition mass (globalRetainedToBlocks partition allowed)) := by
  apply integer_mass_state_relabel (quotientListing vertices partition)
    (quotientListing vertices partition) ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  intro block
  exact (partition_local_retained_mass vertices partition mass allowed block).symm

theorem partition_signed_factor_product (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) :
    AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
      ((((quotientListing vertices partition).elements.map
        (partitionUnsignedBlockFactor vertices partition mass allowed)).prod : Nat) : Int) =
      ((quotientListing vertices partition).elements.map (fun block =>
        blockSignedMassFactor (partitionBlockListing vertices partition block) (fun v => mass v.val)
          (globalRetainedToBlocks partition allowed block))).prod := by
  rw [partition_retained_sign_product vertices partition allowed,
    ← product_map_nat_cast, ← product_map_mul_integer]
  apply congrArg List.prod
  apply List.map_congr_left
  intro block _
  rw [partition_unsigned_factor_local vertices partition mass allowed block]
  rfl

theorem partition_subset_sum_local (vertices : FiniteListing V) (partition : Setoid V) (mass : V → Nat) :
    ((predicateListing vertices.elements vertices.complete).elements.map (fun allowed =>
      AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
        (((((quotientListing vertices partition).elements.map
          (partitionUnsignedBlockFactor vertices partition mass allowed)).prod) *
            partitionQuotientMass vertices partition mass allowed : Nat) : Int))).sum =
      ((partitionRetainedSystemListing vertices partition).elements.map (fun system =>
        ((quotientListing vertices partition).elements.map (fun block =>
          blockSignedMassFactor (partitionBlockListing vertices partition block) (fun v => mass v.val)
            (system block))).prod *
          (partitionVectorHeaderMass vertices partition mass
            (retainedSystemMassVector vertices partition mass system) : Int))).sum := by
  let weight : (V → Prop) → Int := fun allowed =>
    AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
      (((((quotientListing vertices partition).elements.map
        (partitionUnsignedBlockFactor vertices partition mass allowed)).prod) *
          partitionQuotientMass vertices partition mass allowed : Nat) : Int)
  have transported := partition_retained_system_sum vertices partition weight
  refine transported.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro system _
  unfold weight
  rw [Int.natCast_mul, ← Int.mul_assoc,
    partition_signed_factor_product vertices partition mass (blockRetainedToGlobal partition system),
    partition_quotient_mass_vector vertices partition mass (blockRetainedToGlobal partition system),
    global_retained_block_inverse partition system]

theorem block_mass_tag_kernel (vertices : FiniteListing V) (mass : V → Nat)
    (tag : Fin ((vertices.elements.map mass).sum + 1)) :
    ((predicateListing vertices.elements vertices.complete).elements.map (fun allowed =>
      if blockMassTag vertices mass allowed = tag then blockSignedMassFactor vertices mass allowed else 0)).sum =
      blockMassKernel vertices mass tag.val := by
  unfold blockMassKernel
  apply congrArg List.sum
  apply List.map_congr_left
  intro allowed _
  have same : blockMassTag vertices mass allowed = tag ↔
      retainedBlockTotalMass vertices mass allowed = tag.val :=
    ⟨fun equal => congrArg Fin.val equal, fun equal => Fin.ext equal⟩
  by_cases eqTag : blockMassTag vertices mass allowed = tag
  · rw [if_pos eqTag, if_pos (same.mp eqTag)]
  · rw [if_neg eqTag, if_neg (fun equal => eqTag (same.mpr equal))]

theorem partition_block_mass_kernel_sum (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) :
    ((partitionRetainedSystemListing vertices partition).elements.map (fun system =>
      ((quotientListing vertices partition).elements.map (fun block =>
        blockSignedMassFactor (partitionBlockListing vertices partition block) (fun v => mass v.val)
          (system block))).prod *
        (partitionVectorHeaderMass vertices partition mass
          (retainedSystemMassVector vertices partition mass system) : Int))).sum =
      ((partitionMassVectorListing vertices partition mass).elements.map (fun vector =>
        ((quotientListing vertices partition).elements.map (fun block =>
          blockMassKernel (partitionBlockListing vertices partition block) (fun v => mass v.val)
            (vector block).val)).prod * (partitionVectorHeaderMass vertices partition mass vector : Int))).sum := by
  have grouped := weighted_pi_tag_grouping_integer (quotientListing vertices partition)
    (fun block => predicateListing (partitionBlockListing vertices partition block).elements
      (partitionBlockListing vertices partition block).complete)
    (fun block => finListing (((partitionBlockListing vertices partition block).elements.map
      (fun v => mass v.val)).sum + 1))
    (fun block => blockMassTag (partitionBlockListing vertices partition block) (fun v => mass v.val))
    (fun block => blockSignedMassFactor (partitionBlockListing vertices partition block) (fun v => mass v.val))
    (fun vector => (partitionVectorHeaderMass vertices partition mass vector : Int))
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  apply congrArg (fun n => n * (partitionVectorHeaderMass vertices partition mass vector : Int))
  apply congrArg List.prod
  apply List.map_congr_left
  intro block _
  refine Eq.trans ?_ (block_mass_tag_kernel (partitionBlockListing vertices partition block)
    (fun v => mass v.val) (vector block))
  apply congrArg List.sum
  apply List.map_congr_left
  intro allowed _
  by_cases same : blockMassTag (partitionBlockListing vertices partition block)
      (fun v => mass v.val) allowed = vector block
  · simp only [if_pos same]
  · simp only [if_neg same]

/-- Exact inverse-contraction mass recurrence on canonical unordered
blocks. Each mass-vector coefficient is the product of the explicit
signed block kernels. Sorting is a separate labeling step. -/
theorem canonical_inverse_mass_recurrence (vertices : FiniteListing V) (base : V) (mass : V → Nat)
    (size : 2 ≤ vertices.elements.length) :
    (unpointedHeaderMass vertices (fun v => 2 ^ mass v - 1) : Int) =
      AlternatingSign (vertices.elements.length + 1) *
        ((Factorial (vertices.elements.length - 1) *
          (vertices.elements.map (fun v => 2 ^ mass v - 1)).prod : Nat) : Int) +
      ((unrootedPartitionListing vertices).elements.map (fun partition =>
        partitionSieveSign vertices partition *
          ((partitionMassVectorListing vertices partition mass).elements.map (fun vector =>
            ((quotientListing vertices partition).elements.map (fun block =>
              blockMassKernel (partitionBlockListing vertices partition block) (fun v => mass v.val)
                (vector block).val)).prod *
              (partitionVectorHeaderMass vertices partition mass vector : Int))).sum)).sum := by
  rw [unpointed_mass_unsigned_block_expansion vertices base mass size]
  apply congrArg (fun n => AlternatingSign (vertices.elements.length + 1) *
      ((Factorial (vertices.elements.length - 1) *
        (vertices.elements.map (fun v => 2 ^ mass v - 1)).prod : Nat) : Int) + n)
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  apply congrArg (fun n => partitionSieveSign vertices partition * n)
  exact (partition_subset_sum_local vertices partition mass).trans
    (partition_block_mass_kernel_sum vertices partition mass)

end ReducibleFlow.Formal

