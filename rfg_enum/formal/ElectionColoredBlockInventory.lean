module
public import ElectionStrongKernelCounting
public import SignedColoredPartitionArithmetic

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def electionPartitionRegionListing (vertices : FiniteListing V) (partition : Setoid V) :
    FiniteListing (ElectionPartitionRegions partition) :=
  generalPiListing (quotientListing vertices partition)
    (fun block => strongSimpleGraphListing (partitionBlockListing vertices partition block))

noncomputable def electionColoredRegionWeight (vertices : FiniteListing V) (mode : ElectionMode)
    (partition : Setoid V) (marked : Quotient partition → Prop)
    (regions : ElectionPartitionRegions partition) : Int :=
  ((quotientListing vertices partition).elements.map (fun block =>
    if marked block then strongElectionCorrection (partitionBlockListing vertices partition block) mode (regions block)
    else (ValidHeaderNumber (partitionBlockListing vertices partition block) (regions block).val : Int))).prod

theorem election_colored_region_weight_sum (vertices : FiniteListing V) (mode : ElectionMode)
    (partition : Setoid V) (marked : Quotient partition → Prop) :
    ((electionPartitionRegionListing vertices partition).elements.map
      (electionColoredRegionWeight vertices mode partition marked)).sum =
        signedColoredPartitionWeight vertices electionUnmarkedBlockKernel (electionMarkedBlockKernel mode) partition marked := by
  have product := weighted_pi_sum_general_integer (quotientListing vertices partition)
    (fun block => strongSimpleGraphListing (partitionBlockListing vertices partition block))
    (fun block graph =>
      if marked block then strongElectionCorrection (partitionBlockListing vertices partition block) mode graph
      else (ValidHeaderNumber (partitionBlockListing vertices partition block) graph.val : Int))
  refine product.trans ?_
  apply congrArg List.prod
  apply List.map_congr_left
  intro block _
  by_cases selected : marked block
  · simp only [if_pos selected]
    exact strong_election_correction_kernel_listing (partitionBlockListing vertices partition block) mode
  · simp only [if_neg selected]
    exact strong_election_ordinary_kernel_listing (partitionBlockListing vertices partition block)

noncomputable def actualElectionBlockInventory (vertices : FiniteListing V) (mode : ElectionMode)
    (ku km : Nat) : Int :=
  ((unrootedPartitionListing vertices).elements.map (fun partition =>
    ((predicateListing (quotientListing vertices partition).elements
      (quotientListing vertices partition).complete).elements.map (fun marked =>
      if coloredPartitionUnmarkedCount vertices partition marked = ku ∧
          coloredPartitionMarkedCount vertices partition marked = km then
        ((electionPartitionRegionListing vertices partition).elements.map
          (electionColoredRegionWeight vertices mode partition marked)).sum else 0)).sum)).sum

noncomputable def ElectionBlockInventoryNumber (mode : ElectionMode) (n ku km : Nat) : Int :=
  SignedColoredPartitionNumber electionUnmarkedBlockKernel (electionMarkedBlockKernel mode) n ku km

theorem actual_election_block_inventory_formula (vertices : FiniteListing V) (mode : ElectionMode)
    (ku km : Nat) :
    actualElectionBlockInventory vertices mode ku km =
      signedColoredPartitionSum vertices electionUnmarkedBlockKernel (electionMarkedBlockKernel mode) ku km := by
  unfold actualElectionBlockInventory signedColoredPartitionSum signedColoredPartitionCoefficient
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  apply congrArg List.sum
  apply List.map_congr_left
  intro marked _
  unfold signedColoredPartitionContribution
  rw [election_colored_region_weight_sum]

theorem actual_election_block_inventory_by_size (vertices : FiniteListing V) (mode : ElectionMode)
    (ku km : Nat) :
    actualElectionBlockInventory vertices mode ku km =
      ElectionBlockInventoryNumber mode vertices.elements.length ku km :=
  (actual_election_block_inventory_formula vertices mode ku km).trans
    (signed_colored_partition_count_by_size vertices electionUnmarkedBlockKernel (electionMarkedBlockKernel mode) ku km)

theorem election_block_inventory_recurrence (mode : ElectionMode) (n ku km : Nat) :
    ElectionBlockInventoryNumber mode (n + 1) ku km =
      IntPrefixSum (n + 1) (fun i => (Binomial n i : Int) *
        ((if 0 < ku then electionUnmarkedBlockKernel (i + 1) *
          ElectionBlockInventoryNumber mode (n - i) (ku - 1) km else 0) +
        (if 0 < km then electionMarkedBlockKernel mode (i + 1) *
          ElectionBlockInventoryNumber mode (n - i) ku (km - 1) else 0))) :=
  signed_colored_partition_number_recurrence electionUnmarkedBlockKernel (electionMarkedBlockKernel mode) n ku km

theorem election_block_inventory_empty (mode : ElectionMode) (ku km : Nat) :
    ElectionBlockInventoryNumber mode 0 ku km = if ku = 0 ∧ km = 0 then 1 else 0 :=
  signed_colored_partition_number_zero electionUnmarkedBlockKernel (electionMarkedBlockKernel mode) ku km

theorem election_block_inventory_above_bound (mode : ElectionMode) (n ku km : Nat) (large : n < ku + km) :
    ElectionBlockInventoryNumber mode n ku km = 0 :=
  signed_colored_partition_number_above_bound electionUnmarkedBlockKernel (electionMarkedBlockKernel mode) n ku km large

theorem election_block_inventory_nonempty_no_blocks (mode : ElectionMode) (n : Nat) (positive : 0 < n) :
    ElectionBlockInventoryNumber mode n 0 0 = 0 :=
  signed_colored_partition_number_nonempty_no_blocks electionUnmarkedBlockKernel (electionMarkedBlockKernel mode) n positive

theorem actual_election_block_inventory_table_exact (mode : ElectionMode) (n ku km : Nat) :
    signedColoredPartitionTable electionUnmarkedBlockKernel (electionMarkedBlockKernel mode) n ku km =
      actualElectionBlockInventory (finListing n) mode ku km := by
  rw [actual_election_block_inventory_formula]
  exact signed_colored_partition_table_exact electionUnmarkedBlockKernel (electionMarkedBlockKernel mode) n ku km

end ReducibleFlow.Formal

