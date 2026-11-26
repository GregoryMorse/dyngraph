module
public import MassAssemblyFullSizeBoundary
public import TwoProtectedAssemblyBounds

@[expose] public section

/-! Exact ORIGINAL protected full-size kernel. The two physical roots
remain distinct even when their masses coincide. At a discrete partition
every protected block is a singleton and has its original mass only. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}
open Classical

theorem discrete_two_protected_kernel_ordinary (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (different : a ≠ b) (vector : PartitionMassVector vertices (discretePartition V) mass) :
    protectedPartitionKernelCoefficient vertices (discretePartition V) mass a b vector =
      partitionKernelCoefficient vertices (discretePartition V) mass vector := by
  have separated : Quotient.mk (discretePartition V) a ≠ Quotient.mk (discretePartition V) b :=
    fun same => different (Quotient.exact same)
  have removedEmpty (root : V) :
      (subtypeListing (partitionBlockListing vertices (discretePartition V)
        (Quotient.mk (discretePartition V) root)) (fun v => v ≠ ⟨root, rfl⟩)).elements.length = 0 := by
    have impossible : ∀ v : {v : PartitionBlock (discretePartition V)
        (Quotient.mk (discretePartition V) root) // v ≠ ⟨root, rfl⟩}, False := by
      intro v
      exact v.property (Subtype.ext (Quotient.exact v.val.property))
    rw [finite_listing_empty _ impossible]
    rfl
  have localEqual (block : Quotient (discretePartition V)) (tag : Nat) :
      protectedLocalBlockKernel vertices (discretePartition V) mass a b block tag =
        blockMassKernel (partitionBlockListing vertices (discretePartition V) block) (fun v => mass v.val) tag := by
    induction block using Quotient.inductionOn with
    | h vertex =>
      have singleton : (partitionBlockListing vertices (discretePartition V)
          (Quotient.mk (discretePartition V) vertex)).elements.length = 1 := by
        rw [discrete_mass_partition_block_singleton]
        rfl
      by_cases first : vertex = a
      · subst vertex
        rw [protected_local_first_kernel vertices (discretePartition V) mass a b tag separated,
          protected_block_mass_kernel_empty _ _ (mass a) tag (removedEmpty a)]
        exact (block_mass_kernel_singleton _ (fun v => mass v.val) tag singleton ⟨a, rfl⟩).symm
      · by_cases second : vertex = b
        · subst vertex
          rw [protected_local_second_kernel vertices (discretePartition V) mass a b tag separated,
            protected_block_mass_kernel_empty _ _ (mass b) tag (removedEmpty b)]
          exact (block_mass_kernel_singleton _ (fun v => mass v.val) tag singleton ⟨b, rfl⟩).symm
        · exact protected_local_ordinary_kernel vertices (discretePartition V) mass a b _ tag
            (fun same => first (Quotient.exact same)) (fun same => second (Quotient.exact same))
  unfold protectedPartitionKernelCoefficient partitionKernelCoefficient
  apply congrArg List.prod
  exact List.map_congr_left (fun block _ => localEqual block (vector block).val)

theorem discrete_two_protected_kernel_delta (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (different : a ≠ b) (vector : PartitionMassVector vertices (discretePartition V) mass) :
    protectedPartitionKernelCoefficient vertices (discretePartition V) mass a b vector =
      if vector = discretePartitionMassVector vertices mass then 1 else 0 := by
  rw [discrete_two_protected_kernel_ordinary vertices mass a b different,
    discrete_mass_partition_kernel_delta]

theorem discrete_two_protected_whole_vector_sum (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (different : a ≠ b) (observe : PartitionMassVector vertices (discretePartition V) mass → Int) :
    ((partitionMassVectorListing vertices (discretePartition V) mass).elements.map (fun vector =>
      protectedPartitionKernelCoefficient vertices (discretePartition V) mass a b vector * observe vector)).sum =
        observe (discretePartitionMassVector vertices mass) := by
  have changed := List.map_congr_left (l := (partitionMassVectorListing vertices (discretePartition V) mass).elements)
    (f := fun vector => protectedPartitionKernelCoefficient vertices (discretePartition V) mass a b vector * observe vector)
    (g := fun vector => if vector = discretePartitionMassVector vertices mass then
      observe (discretePartitionMassVector vertices mass) else 0) (by
      intro vector _
      rw [discrete_two_protected_kernel_delta vertices mass a b different]
      by_cases same : vector = discretePartitionMassVector vertices mass
      · rw [same]
        simp only [ite_true, Int.one_mul]
      · simp only [same, ite_false, Int.zero_mul])
  rw [changed]
  exact sum_map_single_integer (partitionMassVectorListing vertices (discretePartition V) mass).nodup
    (discretePartitionMassVector vertices mass) ((partitionMassVectorListing vertices (discretePartition V) mass).complete _) _

end ReducibleFlow.Formal

