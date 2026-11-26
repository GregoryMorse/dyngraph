module
public import ElectionHeaderChoiceReindexing

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem election_unmarked_accepted_system_count (vertices : FiniteListing V) (partition : Setoid V)
    (regions : ElectionPartitionRegions partition) (marked : Quotient partition → Prop)
    (cross : ElectionMarkedCrossGraph partition marked) :
    finiteCardinality ⟨electionUnmarkedAcceptedSystemListing vertices partition regions marked cross⟩ =
      ((subtypeListing (quotientListing vertices partition) (fun C => ¬ marked C)).elements.map
        (fun C => ElectionAcceptedHeaderNumber vertices (electionPartitionAssembly partition regions cross.val) C.val)).prod :=
  cardinality_pi_general _ _ _

theorem election_unmarked_header_system_count (vertices : FiniteListing V) (partition : Setoid V)
    (regions : ElectionPartitionRegions partition) (marked : Quotient partition → Prop) :
    finiteCardinality ⟨electionUnmarkedHeaderSystemListing vertices partition regions marked⟩ =
      ((subtypeListing (quotientListing vertices partition) (fun C => ¬ marked C)).elements.map
        (fun C => ValidHeaderNumber (partitionBlockListing vertices partition C.val) (regions C.val).val)).prod :=
  cardinality_pi_general _ _ _

theorem election_marked_cross_accepted_header_total (vertices : FiniteListing V) (partition : Setoid V)
    (regions : ElectionPartitionRegions partition) (marked : Quotient partition → Prop) :
    ((electionMarkedCrossGraphListing vertices partition marked).elements.map (fun cross =>
      ((subtypeListing (quotientListing vertices partition) (fun C => ¬ marked C)).elements.map
        (fun C => ElectionAcceptedHeaderNumber vertices (electionPartitionAssembly partition regions cross.val) C.val)).prod)).sum =
      coloredPartitionHeaderNumber vertices partition marked *
        ((subtypeListing (quotientListing vertices partition) (fun C => ¬ marked C)).elements.map
          (fun C => ValidHeaderNumber (partitionBlockListing vertices partition C.val) (regions C.val).val)).prod := by
  have first := cardinality_sigma (electionMarkedCrossGraphListing vertices partition marked)
    (fun cross => ⟨electionUnmarkedAcceptedSystemListing vertices partition regions marked cross⟩)
    ⟨electionMarkedAcceptedRowsListing vertices partition regions marked⟩
  have second := cardinality_sigma (electionUnmarkedHeaderSystemListing vertices partition regions marked)
    (fun headers => ⟨electionHeaderCrossGraphListing vertices partition regions marked headers⟩)
    ⟨electionSelectedHeaderRowsListing vertices partition regions marked⟩
  have firstRows := congrArg List.sum (List.map_congr_left
    (l := (electionMarkedCrossGraphListing vertices partition marked).elements)
    (fun cross _ => election_unmarked_accepted_system_count vertices partition regions marked cross))
  have secondRows := congrArg List.sum (List.map_congr_left
    (l := (electionUnmarkedHeaderSystemListing vertices partition regions marked).elements)
    (fun headers _ => election_header_cross_graph_count vertices partition regions marked headers))
  calc
    _ = finiteCardinality ⟨electionMarkedAcceptedRowsListing vertices partition regions marked⟩ :=
      (first.trans firstRows).symm
    _ = finiteCardinality ⟨electionSelectedHeaderRowsListing vertices partition regions marked⟩ :=
      election_header_choice_reindexing_count vertices partition regions marked
    _ = _ := by
      rw [second, secondRows, sum_map_constant, Nat.mul_comm,
        ← cardinality_from_listing ⟨electionUnmarkedHeaderSystemListing vertices partition regions marked⟩
          (electionUnmarkedHeaderSystemListing vertices partition regions marked),
        election_unmarked_header_system_count]

end ReducibleFlow.Formal

