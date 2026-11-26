module
public import AnchorMassVectorAssembly

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def massAssemblySum (vertices : FiniteListing V) (mass : V → Nat)
    (value : List Nat → Int) : Int :=
  ((unrootedPartitionListing vertices).elements.map (fun partition =>
    ((partitionMassVectorListing vertices partition mass).elements.map (fun vector =>
      partitionKernelCoefficient vertices partition mass vector *
        value (partitionSortedMassState vertices partition mass vector))).sum)).sum

/-- Full unordered block assembly obeys the anchored recursion used
by the implementation. The independent complement assembly is evaluated
at the sorted union of its state with the anchor block mass. -/
theorem mass_assembly_anchor_recurrence (vertices : FiniteListing V) (anchor : V)
    (mass : V → Nat) (value : List Nat → Int) :
    massAssemblySum vertices mass value =
      ((unrootedAnchorBlockListing vertices anchor).elements.map (fun block =>
        ((finListing (((subtypeListing vertices block.val).elements.map (fun v => mass v.val)).sum + 1)).elements.map
          (fun t => blockMassKernel (subtypeListing vertices block.val) (fun v => mass v.val) t.val *
            massAssemblySum (subtypeListing vertices (fun v => ¬ block.val v)) (fun v => mass v.val)
              (fun state => value (sortedMassList (t.val :: state))))).sum)).sum := by
  unfold massAssemblySum
  rw [unrooted_partition_anchor_sum vertices anchor]
  apply congrArg List.sum
  apply List.map_congr_left
  intro block _
  let complement := subtypeListing vertices (fun v => ¬ block.val v)
  let totals := finListing (((subtypeListing vertices block.val).elements.map (fun v => mass v.val)).sum + 1)
  let partitions := unrootedPartitionListing complement
  let rows : Setoid {v : V // ¬ block.val v} →
      Fin (((subtypeListing vertices block.val).elements.map (fun v => mass v.val)).sum + 1) → Int :=
    fun rest t => ((partitionMassVectorListing complement rest (fun v => mass v.val)).elements.map
      (fun suffix => blockMassKernel (subtypeListing vertices block.val) (fun v => mass v.val) t.val *
        partitionKernelCoefficient complement rest (fun v => mass v.val) suffix *
        value (sortedMassList (t.val :: partitionSortedMassState complement rest (fun v => mass v.val) suffix)))).sum
  have expanded :
      (partitions.elements.map (fun rest =>
        ((partitionMassVectorListing vertices (joinUnrootedAnchorPartition ⟨block, rest⟩) mass).elements.map
          (fun vector => partitionKernelCoefficient vertices (joinUnrootedAnchorPartition ⟨block, rest⟩) mass vector *
            value (partitionSortedMassState vertices (joinUnrootedAnchorPartition ⟨block, rest⟩) mass vector))).sum)).sum =
        (partitions.elements.map (fun rest => (totals.elements.map (rows rest)).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro rest _
    exact anchored_partition_mass_vector_sum vertices ⟨block, rest⟩ mass value
  rw [expanded, sum_map_exchange_integer partitions.elements totals.elements rows]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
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

noncomputable def inverseAssemblyValue (n : Nat) (state : List Nat) : Int :=
  if state.length = n then 0 else
    AlternatingSign (n - state.length + 1) * (listHeaderMass state : Int)

theorem inverse_assembly_value_term (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (vector : PartitionMassVector vertices partition mass) :
    partitionKernelCoefficient vertices partition mass vector *
        inverseAssemblyValue vertices.elements.length (partitionSortedMassState vertices partition mass vector) =
      partitionSieveSign vertices partition * partitionKernelCoefficient vertices partition mass vector *
        (partitionVectorHeaderMass vertices partition mass vector : Int) := by
  have length : (partitionSortedMassState vertices partition mass vector).length =
      (quotientListing vertices partition).elements.length := by
    unfold partitionSortedMassState
    rw [sorted_mass_list_length, List.length_map]
  have state := partition_vector_sorted_header_mass vertices partition mass vector
  change partitionVectorHeaderMass vertices partition mass vector =
    listHeaderMass (partitionSortedMassState vertices partition mass vector) at state
  unfold inverseAssemblyValue partitionSieveSign
  rw [length, ← state]
  by_cases same : (quotientListing vertices partition).elements.length = vertices.elements.length
  · rw [if_pos same, if_pos same, Int.mul_zero, Int.zero_mul, Int.zero_mul]
  · rw [if_neg same, if_neg same, ← Int.mul_assoc, Int.mul_comm (partitionKernelCoefficient vertices partition mass vector)]

/-- The mathematical graph mass equals the numerical assembly form:
the factorial cycle term plus the signed recursive sorted-state sum. -/
theorem assembled_inverse_mass_recurrence (vertices : FiniteListing V) (anchor : V) (mass : V → Nat)
    (size : 2 ≤ vertices.elements.length) :
    (unpointedHeaderMass vertices (fun v => 2 ^ mass v - 1) : Int) =
      AlternatingSign (vertices.elements.length + 1) *
        ((Factorial (vertices.elements.length - 1) *
          (vertices.elements.map (fun v => 2 ^ mass v - 1)).prod : Nat) : Int) +
        massAssemblySum vertices mass (inverseAssemblyValue vertices.elements.length) := by
  rw [canonical_inverse_mass_recurrence vertices anchor mass size]
  apply congrArg (fun term => AlternatingSign (vertices.elements.length + 1) *
    ((Factorial (vertices.elements.length - 1) *
      (vertices.elements.map (fun v => 2 ^ mass v - 1)).prod : Nat) : Int) + term)
  unfold massAssemblySum
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  rw [← sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  rw [← Int.mul_assoc]
  exact (inverse_assembly_value_term vertices partition mass vector).symm

end ReducibleFlow.Formal

