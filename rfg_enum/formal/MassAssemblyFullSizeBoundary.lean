module
public import MassAssemblyFullPartitionLabels

@[expose] public section

/-! Exact coefficient-one boundary of the ORIGINAL whole mass assembly:
full-size partitions are discrete, their singleton kernels force the
original mass vector, and the full stratum is one original sorted state. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem discrete_mass_partition_kernel_delta (vertices : FiniteListing V) (mass : V → Nat)
    (vector : PartitionMassVector vertices (discretePartition V) mass) :
    partitionKernelCoefficient vertices (discretePartition V) mass vector =
      if vector = discretePartitionMassVector vertices mass then 1 else 0 := by
  classical
  have localKernel (block : Quotient (discretePartition V)) (tag : Nat) :
      blockMassKernel (partitionBlockListing vertices (discretePartition V) block)
        (fun vertex => mass vertex.val) tag =
      if tag = (discretePartitionMassVector vertices mass block).val then 1 else 0 := by
    induction block using Quotient.inductionOn with
    | h vertex =>
      have size : (partitionBlockListing vertices (discretePartition V)
          (Quotient.mk (discretePartition V) vertex)).elements.length = 1 := by
        rw [discrete_mass_partition_block_singleton]
        rfl
      rw [discrete_mass_partition_vector_value]
      exact block_mass_kernel_singleton _ _ tag size ⟨vertex, rfl⟩
  unfold partitionKernelCoefficient
  have values := List.map_congr_left (l := (quotientListing vertices (discretePartition V)).elements)
    (fun block _ => localKernel block (vector block).val)
  rw [values]
  by_cases same : vector = discretePartitionMassVector vertices mass
  · rw [same]
    simp only [ite_true]
    have ones : ∀ keys : List (Quotient (discretePartition V)), (keys.map (fun _ => (1 : Int))).prod = 1 := by
      intro keys
      induction keys with
      | nil => rfl
      | cons _ keys ih => simp only [List.map_cons, List.prod_cons, ih, Int.one_mul]
    exact ones _
  · rw [ite_eq_right same]
    have missing : ∃ block, (vector block).val ≠ (discretePartitionMassVector vertices mass block).val :=
      Classical.byContradiction (fun absent => same (funext (fun block =>
        Fin.ext (Classical.not_not.mp (fun different => absent ⟨block, different⟩)))))
    obtain ⟨block, different⟩ := missing
    apply list_product_zero_member_integer
    exact List.mem_map.mpr ⟨block, (quotientListing vertices (discretePartition V)).complete block, ite_eq_right different⟩

theorem discrete_mass_partition_whole_vector_sum (vertices : FiniteListing V) (mass : V → Nat)
    (value : List Nat → Int) :
    ((partitionMassVectorListing vertices (discretePartition V) mass).elements.map (fun vector =>
      partitionKernelCoefficient vertices (discretePartition V) mass vector *
        value (partitionSortedMassState vertices (discretePartition V) mass vector))).sum =
      value (sortedMassList (vertices.elements.map mass)) := by
  classical
  have changed := List.map_congr_left (l := (partitionMassVectorListing vertices (discretePartition V) mass).elements)
    (f := fun vector => partitionKernelCoefficient vertices (discretePartition V) mass vector *
      value (partitionSortedMassState vertices (discretePartition V) mass vector))
    (g := fun vector => if vector = discretePartitionMassVector vertices mass then
      value (sortedMassList (vertices.elements.map mass)) else 0) (by
        intro vector _
        rw [discrete_mass_partition_kernel_delta]
        by_cases same : vector = discretePartitionMassVector vertices mass
        · rw [same]
          simp only [ite_true, Int.one_mul, discrete_mass_partition_vector_state]
        · simp only [same, ite_false, Int.zero_mul])
  rw [changed]
  exact sum_map_single_integer (partitionMassVectorListing vertices (discretePartition V) mass).nodup
    (discretePartitionMassVector vertices mass) ((partitionMassVectorListing vertices (discretePartition V) mass).complete _) _

theorem mass_assembly_original_full_size_stratum (vertices : FiniteListing V) (mass : V → Nat)
    (value : List Nat → Int) :
    massAssemblySum vertices mass (fun state => if state.length = vertices.elements.length then value state else 0) =
      value (sortedMassList (vertices.elements.map mass)) := by
  classical
  unfold massAssemblySum
  have changed := List.map_congr_left (l := (unrootedPartitionListing vertices).elements)
    (f := fun partition => ((partitionMassVectorListing vertices partition mass).elements.map (fun vector =>
      partitionKernelCoefficient vertices partition mass vector *
        (if (partitionSortedMassState vertices partition mass vector).length = vertices.elements.length then
          value (partitionSortedMassState vertices partition mass vector) else 0))).sum)
    (g := fun partition => if partition = discretePartition V then
      value (sortedMassList (vertices.elements.map mass)) else 0) (by
        intro partition _
        by_cases same : partition = discretePartition V
        · subst partition
          rw [ite_eq_left (rfl : discretePartition V = discretePartition V)]
          have lengths (vector : PartitionMassVector vertices (discretePartition V) mass) :
              (partitionSortedMassState vertices (discretePartition V) mass vector).length = vertices.elements.length := by
            unfold partitionSortedMassState
            rw [sorted_mass_list_length, List.length_map, discrete_mass_partition_size]
          simp only [lengths, ite_true]
          exact discrete_mass_partition_whole_vector_sum vertices mass value
        · rw [ite_eq_right same]
          have proper : (quotientListing vertices partition).elements.length ≠ vertices.elements.length :=
            fun full => same (mass_partition_full_block_count_discrete vertices partition full)
          have zero := List.map_congr_left (l := (partitionMassVectorListing vertices partition mass).elements)
            (f := fun vector => partitionKernelCoefficient vertices partition mass vector *
              (if (partitionSortedMassState vertices partition mass vector).length = vertices.elements.length then
                value (partitionSortedMassState vertices partition mass vector) else 0))
            (g := fun _ => (0 : Int)) (by
              intro vector _
              have lengths : (partitionSortedMassState vertices partition mass vector).length =
                  (quotientListing vertices partition).elements.length := by
                unfold partitionSortedMassState
                rw [sorted_mass_list_length, List.length_map]
              rw [lengths, ite_eq_right proper, Int.mul_zero])
          rw [zero, sum_map_zero_integer])
  rw [changed]
  exact sum_map_single_integer (unrootedPartitionListing vertices).nodup (discretePartition V)
    ((unrootedPartitionListing vertices).complete _) _

theorem list_mass_assembly_original_full_size_stratum (weights : List Nat) (value : List Nat → Int) :
    listMassAssemblySum weights (fun state => if state.length = weights.length then value state else 0) =
      value (sortedMassList weights) := by
  have full := mass_assembly_original_full_size_stratum (finListing weights.length)
    (fun i => weights[i.val]'i.isLt) value
  rw [fin_listing_length, indexed_mass_values] at full
  exact full

end ReducibleFlow.Formal

