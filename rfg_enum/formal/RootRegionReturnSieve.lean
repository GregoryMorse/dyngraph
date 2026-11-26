module
public import PartitionReturnSieve

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem root_region_partition_return_count (vertices : FiniteListing V) (h : V)
    (nontrivial : ∃ v, v ≠ h) :
    (StrongRootNumber vertices.elements.length : Int) =
      ((pointedPartitionListing vertices h).elements.map
        (fun partition => (finiteCardinality ⟨partitionReturnAssemblyListing vertices partition⟩ : Int))).sum := by
  have coreCount : (StrongRootNumber vertices.elements.length : Int) =
      ((rootSourceCoreListing vertices h).elements.map (fun core => (coreReturnWeight vertices core : Int))).sum :=
    (congrArg Int.ofNat (root_region_count_formula vertices h nontrivial)).trans (sum_map_nat_cast _ _).symm
  have assemblyCount := source_core_pool_assembly_weighted_count (h := h) vertices (fun core => (coreReturnWeight vertices core : Int))
  have weights : ((sourcePoolRegionAssemblyListing vertices h).elements.map
      (fun data => (coreReturnWeight vertices (sourcePoolRegionAssemblyToCore vertices data) : Int))).sum =
      ((sourcePoolRegionAssemblyListing vertices h).elements.map
        (fun data => (finiteCardinality ⟨partitionSinkReturnBitsListing vertices data.fst data.snd.snd.val⟩ : Int))).sum :=
    congrArg List.sum (List.map_congr_left
      (fun data _ => congrArg Int.ofNat (source_pool_assembly_return_weight vertices nontrivial data)))
  have rows := weighted_sigma_sum_integer (pointedPartitionListing vertices h)
    (partitionReachablePoolAssemblyListing unitListing vertices)
    (fun data => (finiteCardinality ⟨partitionSinkReturnBitsListing vertices data.fst data.snd.snd.val⟩ : Int))
  have inner : ∀ partition : PointedPartition V h,
      ((partitionReachablePoolAssemblyListing unitListing vertices partition).elements.map
        (fun assembly => (finiteCardinality ⟨partitionSinkReturnBitsListing vertices partition assembly.snd.val⟩ : Int))).sum =
      (finiteCardinality ⟨partitionReturnAssemblyListing vertices partition⟩ : Int) := by
    intro partition
    rw [sum_map_nat_cast]
    exact congrArg Int.ofNat (cardinality_sigma (partitionReachablePoolAssemblyListing unitListing vertices partition)
      (fun assembly => ⟨partitionSinkReturnBitsListing vertices partition assembly.snd.val⟩)
      ⟨partitionReturnAssemblyListing vertices partition⟩).symm
  exact coreCount.trans (assemblyCount.trans (weights.trans (rows.trans
    (congrArg List.sum (List.map_congr_left (fun partition _ => inner partition))))))

theorem root_region_signed_partition_sieve (vertices : FiniteListing V) (h : V)
    (nontrivial : ∃ v, v ≠ h) :
    (StrongRootNumber vertices.elements.length : Int) =
      ((pointedPartitionListing vertices h).elements.map (fun partition =>
        ((predicateCandidates (partitionRootListing vertices partition).elements).map (fun marked =>
          AlternatingSign (selectionSize (partitionRootListing vertices partition).elements marked) *
            (finiteCardinality ⟨partitionReachableMarkedSinkPoolAssemblyListing unitListing vertices partition marked⟩ : Int) *
              (2 ^ ((subtypeListing vertices (fun v => v ≠ h)).elements.length -
                selectionSize (subtypeListing vertices (fun v => v ≠ h)).elements
                  (fun v => marked (regionAssemblyHeaderOwner partition v))) : Nat))).sum)).sum := by
  rw [root_region_partition_return_count vertices h nontrivial]
  exact congrArg List.sum (List.map_congr_left
    (fun partition _ => partition_return_assembly_signed_sieve vertices partition))

end ReducibleFlow.Formal

