module
public import ElectionMarkedCrossWeights

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem election_assembly_marking_sum_listing (vertices : FiniteListing V) (mode : ElectionMode)
    (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (cross : ElectionPartitionCrossGraph partition) :
    electionAssemblyMarkingSum vertices mode (electionPartitionAssembly partition regions cross) =
      ((predicateListing (quotientListing vertices partition).elements
        (quotientListing vertices partition).complete).elements.map (fun marked =>
          electionAssemblyMarkedWeight vertices mode (electionPartitionAssembly partition regions cross) marked)).sum := by
  unfold electionAssemblyMarkingSum signedBinaryProductSum electionAssemblyMarkedWeight
  dsimp only [electionPartitionAssembly]
  simp only [predicateListing, listingFromCover]
  rw [uniqueList_eq_of_nodup (predicateCandidates_nodup (quotientListing vertices partition).nodup)]

theorem election_partition_signed_acyclic_inventory (vertices : FiniteListing V) (mode : ElectionMode)
    (partition : Setoid V) :
    ((electionPartitionRegionListing vertices partition).elements.map (fun regions =>
      ((electionPartitionCrossGraphListing vertices partition).elements.map (fun cross =>
        electionAssemblyMarkingSum vertices mode (electionPartitionAssembly partition regions cross))).sum)).sum =
      ((predicateListing (quotientListing vertices partition).elements
        (quotientListing vertices partition).complete).elements.map (fun marked =>
          signedColoredPartitionWeight vertices electionUnmarkedBlockKernel (electionMarkedBlockKernel mode)
            partition marked * (coloredPartitionHeaderNumber vertices partition marked : Int))).sum := by
  let markings := predicateListing (quotientListing vertices partition).elements
    (quotientListing vertices partition).complete
  have row (regions : ElectionPartitionRegions partition) :
      ((electionPartitionCrossGraphListing vertices partition).elements.map (fun cross =>
        electionAssemblyMarkingSum vertices mode (electionPartitionAssembly partition regions cross))).sum =
        (markings.elements.map (fun marked => (coloredPartitionHeaderNumber vertices partition marked : Int) *
          electionColoredRegionWeight vertices mode partition marked regions)).sum := by
    have expand := congrArg List.sum (List.map_congr_left
      (l := (electionPartitionCrossGraphListing vertices partition).elements)
      (fun cross _ => election_assembly_marking_sum_listing vertices mode partition regions cross))
    rw [expand]
    refine (sum_map_exchange_integer (electionPartitionCrossGraphListing vertices partition).elements
      markings.elements (fun cross marked => electionAssemblyMarkedWeight vertices mode
        (electionPartitionAssembly partition regions cross) marked)).trans ?_
    exact congrArg List.sum (List.map_congr_left (fun marked _ =>
      election_marked_cross_weight_sum vertices mode partition regions marked))
  have rows := congrArg List.sum (List.map_congr_left
    (l := (electionPartitionRegionListing vertices partition).elements) (fun regions _ => row regions))
  rw [rows, sum_map_exchange_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro marked _
  rw [sum_map_mul_left_integer, election_colored_region_weight_sum, Int.mul_comm]

theorem actual_election_acyclic_inventory_unrestricted (vertices : FiniteListing V) (mode : ElectionMode) :
    (ElectionGraphNumber mode vertices.elements.length : Int) =
      ((unrootedPartitionListing vertices).elements.map (fun partition =>
        ((predicateListing (quotientListing vertices partition).elements
          (quotientListing vertices partition).complete).elements.map (fun marked =>
            signedColoredPartitionWeight vertices electionUnmarkedBlockKernel (electionMarkedBlockKernel mode)
              partition marked * (coloredPartitionHeaderNumber vertices partition marked : Int))).sum)).sum := by
  rw [actual_election_signed_assembly_formula, election_assembly_fiber_integer_sum]
  exact congrArg List.sum (List.map_congr_left (fun partition _ =>
    election_partition_signed_acyclic_inventory vertices mode partition))

end ReducibleFlow.Formal

