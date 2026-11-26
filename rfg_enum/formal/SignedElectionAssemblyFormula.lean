module
public import ElectionAssemblyHeaderWeights
public import SignedBinaryProductExpansion

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def electionAssemblyMarkedWeight (vertices : FiniteListing V) (mode : ElectionMode)
    (data : ElectionSCCAssembly V) (selected : Quotient data.partition → Prop) : Int :=
  signedMarkedProduct (quotientListing vertices data.partition).elements
    (fun C => (ElectionAcceptedHeaderNumber vertices data C : Int))
    (electionAssemblySourceCorrection vertices mode data) selected

noncomputable def electionAssemblyMarkingSum (vertices : FiniteListing V) (mode : ElectionMode)
    (data : ElectionSCCAssembly V) : Int :=
  signedBinaryProductSum (quotientListing vertices data.partition).elements
    (fun C => (ElectionAcceptedHeaderNumber vertices data C : Int))
    (electionAssemblySourceCorrection vertices mode data)

theorem election_assembly_corrected_product (vertices : FiniteListing V) (mode : ElectionMode)
    (data : ElectionSCCAssembly V) :
    ((quotientListing vertices data.partition).elements.map (fun C =>
      (ElectionAcceptedHeaderNumber vertices data C : Int) + electionAssemblySourceCorrection vertices mode data C)).prod =
      electionAssemblyIndicator mode data := by
  have cells : ((quotientListing vertices data.partition).elements.map (fun C =>
      (ElectionAcceptedHeaderNumber vertices data C : Int) + electionAssemblySourceCorrection vertices mode data C)) =
      (quotientListing vertices data.partition).elements.map
        (fun C => if ElectionAssemblyCellValid mode data C then (1 : Int) else 0) :=
    List.map_congr_left (fun C _ => election_assembly_cell_weight vertices mode data C)
  rw [cells, signed_indicator_product]
  have allIff : AllHit (quotientListing vertices data.partition).elements (ElectionAssemblyCellValid mode data) ↔
      ElectionAssemblyNonSourceValid data ∧ ElectionAssemblySourcesValid mode data :=
    (Iff.intro (fun all C => all C ((quotientListing vertices data.partition).complete C))
      (fun all C _ => all C)).trans (election_assembly_cells_valid_iff mode data)
  unfold electionAssemblyIndicator
  by_cases valid : ElectionAssemblyNonSourceValid data ∧ ElectionAssemblySourcesValid mode data
  · rw [if_pos (allIff.mpr valid), if_pos valid]
  · rw [if_neg (fun all => valid (allIff.mp all)), if_neg valid]

theorem election_assembly_signed_marking_identity (vertices : FiniteListing V) (mode : ElectionMode)
    (data : ElectionSCCAssembly V) :
    electionAssemblyMarkingSum vertices mode data = electionAssemblyIndicator mode data :=
  (signed_binary_product_expansion (quotientListing vertices data.partition).elements
    (quotientListing vertices data.partition).nodup
    (fun C => (ElectionAcceptedHeaderNumber vertices data C : Int))
    (electionAssemblySourceCorrection vertices mode data)).trans (election_assembly_corrected_product vertices mode data)

theorem election_non_source_marking_zero (vertices : FiniteListing V) (mode : ElectionMode)
    (data : ElectionSCCAssembly V) (selected : Quotient data.partition → Prop)
    (C : Quotient data.partition) (chosen : selected C)
    (nonSource : ¬ Source (BlockCross data.cross (Quotient.mk data.partition)) C) :
    electionAssemblyMarkedWeight vertices mode data selected = 0 :=
  signed_marked_product_zero_at (quotientListing vertices data.partition).elements
    (fun C => (ElectionAcceptedHeaderNumber vertices data C : Int))
    (electionAssemblySourceCorrection vertices mode data) selected C ((quotientListing vertices data.partition).complete C)
      chosen (by unfold electionAssemblySourceCorrection; rw [if_neg nonSource])

theorem actual_election_signed_assembly_formula (vertices : FiniteListing V) (mode : ElectionMode) :
    (ElectionGraphNumber mode vertices.elements.length : Int) =
      ((electionAssemblyListing vertices).elements.map (electionAssemblyMarkingSum vertices mode)).sum := by
  refine (actual_election_assembly_indicator_formula vertices mode).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro data _
  exact (election_assembly_signed_marking_identity vertices mode data).symm

end ReducibleFlow.Formal

