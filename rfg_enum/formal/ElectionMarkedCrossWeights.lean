module
public import ElectionHeaderChoiceCounting
public import IntegerMarkedProducts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def electionMarkedRegionCorrectionProduct (vertices : FiniteListing V) (mode : ElectionMode)
    (partition : Setoid V) (regions : ElectionPartitionRegions partition) (marked : Quotient partition → Prop) : Int :=
  ((subtypeListing (quotientListing vertices partition) marked).elements.map (fun C =>
    strongElectionCorrection (partitionBlockListing vertices partition C.val) mode (regions C.val))).prod

theorem election_marked_source_cross_weight (vertices : FiniteListing V) (mode : ElectionMode)
    (partition : Setoid V) (regions : ElectionPartitionRegions partition) (marked : Quotient partition → Prop)
    (cross : ElectionMarkedCrossGraph partition marked) :
    electionAssemblyMarkedWeight vertices mode (electionPartitionAssembly partition regions cross.val) marked =
      electionMarkedRegionCorrectionProduct vertices mode partition regions marked *
        (((subtypeListing (quotientListing vertices partition) (fun C => ¬ marked C)).elements.map
          (fun C => ElectionAcceptedHeaderNumber vertices
            (electionPartitionAssembly partition regions cross.val) C.val)).prod : Nat) := by
  unfold electionAssemblyMarkedWeight
  change signedMarkedProduct (quotientListing vertices partition).elements
    (fun C => (ElectionAcceptedHeaderNumber vertices (electionPartitionAssembly partition regions cross.val) C : Int))
    (electionAssemblySourceCorrection vertices mode (electionPartitionAssembly partition regions cross.val)) marked = _
  dsimp only [electionPartitionAssembly]
  rw [signed_marked_product_subtype_split, product_map_nat_cast]
  apply congrArg (fun value : Int => value *
    (((subtypeListing (quotientListing vertices partition) (fun C => ¬ marked C)).elements.map
      (fun C => ElectionAcceptedHeaderNumber vertices
        (electionPartitionAssembly partition regions cross.val) C.val)).prod : Nat))
  apply congrArg List.prod
  apply List.map_congr_left
  intro C _
  unfold electionAssemblySourceCorrection
  rw [if_pos (cross.property C.val C.property)]
  rfl

theorem election_unmarked_cross_failure_weight_zero (vertices : FiniteListing V) (mode : ElectionMode)
    (partition : Setoid V) (regions : ElectionPartitionRegions partition) (marked : Quotient partition → Prop)
    (cross : ElectionPartitionCrossGraph partition) (failure : ¬ ElectionMarkedCrossSources partition marked cross) :
    electionAssemblyMarkedWeight vertices mode (electionPartitionAssembly partition regions cross) marked = 0 := by
  have failing : ∃ C, marked C ∧ ¬ Source (BlockCross cross.val (Quotient.mk partition)) C :=
    Classical.byContradiction (fun absent => failure (fun C chosen =>
      Classical.byContradiction (fun nonSource => absent ⟨C, chosen, nonSource⟩)))
  obtain ⟨C, chosen, nonSource⟩ := failing
  exact election_non_source_marking_zero vertices mode
    (electionPartitionAssembly partition regions cross) marked C chosen nonSource

theorem election_colored_region_subtype_split (vertices : FiniteListing V) (mode : ElectionMode)
    (partition : Setoid V) (regions : ElectionPartitionRegions partition) (marked : Quotient partition → Prop) :
    electionColoredRegionWeight vertices mode partition marked regions =
      electionMarkedRegionCorrectionProduct vertices mode partition regions marked *
        (((subtypeListing (quotientListing vertices partition) (fun C => ¬ marked C)).elements.map
          (fun C => ValidHeaderNumber (partitionBlockListing vertices partition C.val) (regions C.val).val)).prod : Nat) := by
  change signedMarkedProduct (quotientListing vertices partition).elements
    (fun C => (ValidHeaderNumber (partitionBlockListing vertices partition C) (regions C).val : Int))
    (fun C => strongElectionCorrection (partitionBlockListing vertices partition C) mode (regions C)) marked = _
  rw [signed_marked_product_subtype_split, product_map_nat_cast]
  rfl

theorem election_marked_cross_weight_sum (vertices : FiniteListing V) (mode : ElectionMode)
    (partition : Setoid V) (regions : ElectionPartitionRegions partition) (marked : Quotient partition → Prop) :
    ((electionPartitionCrossGraphListing vertices partition).elements.map (fun cross =>
      electionAssemblyMarkedWeight vertices mode (electionPartitionAssembly partition regions cross) marked)).sum =
      (coloredPartitionHeaderNumber vertices partition marked : Int) *
        electionColoredRegionWeight vertices mode partition marked regions := by
  have restricted := weighted_subtype_sum_integer (electionPartitionCrossGraphListing vertices partition)
    (ElectionMarkedCrossSources partition marked)
    (fun cross => electionAssemblyMarkedWeight vertices mode (electionPartitionAssembly partition regions cross) marked)
  have restrictionRows := congrArg List.sum (List.map_congr_left
    (l := (electionPartitionCrossGraphListing vertices partition).elements)
    (fun cross _ => (show (if ElectionMarkedCrossSources partition marked cross then
        electionAssemblyMarkedWeight vertices mode (electionPartitionAssembly partition regions cross) marked else 0) =
          electionAssemblyMarkedWeight vertices mode (electionPartitionAssembly partition regions cross) marked from by
      by_cases sources : ElectionMarkedCrossSources partition marked cross
      · rw [if_pos sources]
      · rw [if_neg sources, election_unmarked_cross_failure_weight_zero vertices mode partition regions marked cross sources])))
  have weights := congrArg List.sum (List.map_congr_left
    (l := (electionMarkedCrossGraphListing vertices partition marked).elements)
    (fun cross _ => election_marked_source_cross_weight vertices mode partition regions marked cross))
  calc
    _ = ((electionMarkedCrossGraphListing vertices partition marked).elements.map (fun cross =>
      electionAssemblyMarkedWeight vertices mode (electionPartitionAssembly partition regions cross.val) marked)).sum :=
      (restricted.trans restrictionRows).symm
    _ = _ := by
      rw [weights, sum_map_mul_left_integer, sum_map_nat_cast,
        election_marked_cross_accepted_header_total, Int.natCast_mul,
        election_colored_region_subtype_split]
      rw [← Int.mul_assoc, Int.mul_comm (electionMarkedRegionCorrectionProduct vertices mode partition regions marked),
        Int.mul_assoc]

end ReducibleFlow.Formal

