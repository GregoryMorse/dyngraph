module
public import ElectionAcyclicInventoryBridge
public import IntegerPairTagGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def ElectionAcyclicInventoryNumber (mode : ElectionMode) (n ku km : Nat) : Int :=
  SignedColoredAcyclicInventoryNumber electionUnmarkedBlockKernel (electionMarkedBlockKernel mode) n ku km

theorem election_partition_acyclic_color_sum (vertices : FiniteListing V) (mode : ElectionMode)
    (partition : Setoid V) :
    ((predicateListing (quotientListing vertices partition).elements
      (quotientListing vertices partition).complete).elements.map (fun marked =>
        signedColoredPartitionWeight vertices electionUnmarkedBlockKernel (electionMarkedBlockKernel mode)
          partition marked * (coloredPartitionHeaderNumber vertices partition marked : Int))).sum =
      IntPrefixSum (vertices.elements.length + 1) (fun ku => IntPrefixSum (vertices.elements.length + 1)
        (fun km => signedColoredAcyclicPartitionCoefficient vertices electionUnmarkedBlockKernel
          (electionMarkedBlockKernel mode) ku km partition)) := by
  have bounds (marked : Quotient partition → Prop) :
      coloredPartitionUnmarkedCount vertices partition marked < vertices.elements.length + 1 ∧
      coloredPartitionMarkedCount vertices partition marked < vertices.elements.length + 1 := by
    have total := colored_partition_counts_total vertices partition marked
    have bound := partition_block_count_bound vertices partition
    omega
  have grouped := integer_pair_tag_prefix_grouping
    (predicateListing (quotientListing vertices partition).elements
      (quotientListing vertices partition).complete).elements
    (vertices.elements.length + 1) (vertices.elements.length + 1)
    (coloredPartitionUnmarkedCount vertices partition) (coloredPartitionMarkedCount vertices partition)
    (fun marked _ => bounds marked)
    (fun marked => signedColoredPartitionWeight vertices electionUnmarkedBlockKernel
      (electionMarkedBlockKernel mode) partition marked * (coloredPartitionHeaderNumber vertices partition marked : Int))
  refine grouped.trans ?_
  apply int_prefix_sum_congr
  intro ku _
  apply int_prefix_sum_congr
  intro km _
  unfold signedColoredAcyclicPartitionCoefficient signedColoredPartitionContribution
  apply congrArg List.sum
  apply List.map_congr_left
  intro marked _
  by_cases hit : coloredPartitionUnmarkedCount vertices partition marked = ku ∧
      coloredPartitionMarkedCount vertices partition marked = km
  · rw [if_pos hit, if_pos hit]
  · rw [if_neg hit, if_neg hit, Int.zero_mul]

theorem actual_election_acyclic_inventory_color_sum (vertices : FiniteListing V) (mode : ElectionMode) :
    (ElectionGraphNumber mode vertices.elements.length : Int) =
      IntPrefixSum (vertices.elements.length + 1) (fun ku => IntPrefixSum (vertices.elements.length + 1)
        (fun km => signedColoredAcyclicInventorySum vertices electionUnmarkedBlockKernel
          (electionMarkedBlockKernel mode) ku km)) := by
  rw [actual_election_acyclic_inventory_unrestricted]
  have grouped := congrArg List.sum (List.map_congr_left
    (l := (unrootedPartitionListing vertices).elements)
    (fun partition _ => election_partition_acyclic_color_sum vertices mode partition))
  refine grouped.trans ?_
  rw [int_prefix_sum_list_exchange]
  exact int_prefix_sum_congr _ _ _ (fun _ _ => int_prefix_sum_list_exchange _ _ _)

theorem actual_election_acyclic_inventory_numeric_sum (mode : ElectionMode) (n : Nat) :
    (ElectionGraphNumber mode n : Int) =
      IntPrefixSum (n + 1) (fun ku => IntPrefixSum (n + 1)
        (fun km => ElectionAcyclicInventoryNumber mode n ku km)) := by
  have actual := actual_election_acyclic_inventory_color_sum (finListing n) mode
  rw [fin_listing_length] at actual
  exact actual

theorem election_acyclic_inventory_empty (mode : ElectionMode) (ku km : Nat) :
    ElectionAcyclicInventoryNumber mode 0 ku km = if ku = 0 ∧ km = 0 then 1 else 0 :=
  signed_colored_acyclic_inventory_empty (finListing 0) (fun v => Fin.elim0 v)
    electionUnmarkedBlockKernel (electionMarkedBlockKernel mode) ku km

theorem election_acyclic_inventory_above_bound (mode : ElectionMode) (n ku km : Nat) (large : n < ku + km) :
    ElectionAcyclicInventoryNumber mode n ku km = 0 :=
  signed_colored_acyclic_inventory_above_bound (finListing n) electionUnmarkedBlockKernel
    (electionMarkedBlockKernel mode) ku km ((fin_listing_length n).symm ▸ large)

theorem election_acyclic_inventory_nonempty_no_blocks (mode : ElectionMode) (n : Nat) (positive : 0 < n) :
    ElectionAcyclicInventoryNumber mode n 0 0 = 0 :=
  signed_colored_acyclic_inventory_nonempty_no_blocks (finListing n) electionUnmarkedBlockKernel
    (electionMarkedBlockKernel mode) ⟨0, positive⟩

theorem election_acyclic_inventory_by_size (vertices : FiniteListing V) (mode : ElectionMode) (ku km : Nat) :
    signedColoredAcyclicInventorySum vertices electionUnmarkedBlockKernel (electionMarkedBlockKernel mode) ku km =
      ElectionAcyclicInventoryNumber mode vertices.elements.length ku km :=
  signed_colored_acyclic_inventory_by_size vertices electionUnmarkedBlockKernel (electionMarkedBlockKernel mode) ku km

end ReducibleFlow.Formal

