module
public import ShiftCiFixedRootCountModels

@[expose] public section

/-! BOTH complete pair/frame order maps for the ORIGINAL degree-zero
family. All physical fixed pairs, including coincidence, are retained;
the arbitrary dependent weight is instantiated with the whole graph count. -/
namespace ReducibleFlow.Formal

variable {V : Type}

abbrev DegreeEndpointRegionMarks {permutation : LabelIso V V} (frame : EndpointUnmarkedFrame permutation) :=
  {pair : DegreePermutationFixedPair permutation //
    (frame.sourceOnly.val pair.val.fst ∨ frame.isolated.val pair.val.fst) ∧
    (frame.sinkOnly.val pair.val.snd ∨ frame.isolated.val pair.val.snd)}

noncomputable def degreeEndpointRegionMarksListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (frame : EndpointUnmarkedFrame permutation) : FiniteListing (DegreeEndpointRegionMarks frame) :=
  subtypeListing (degreePermutationFixedPairListing vertices permutation) _

abbrev DegreeEndpointPairFramePopulation (permutation : LabelIso V V) :=
  (pair : DegreePermutationFixedPair permutation) × EndpointRegionFrame permutation pair.val.fst pair.val.snd

abbrev DegreeEndpointFrameMarkPopulation (permutation : LabelIso V V) :=
  (frame : EndpointUnmarkedFrame permutation) × DegreeEndpointRegionMarks frame

def degreeEndpointPairFrameToMarks {permutation : LabelIso V V} (population : DegreeEndpointPairFramePopulation permutation) :
    DegreeEndpointFrameMarkPopulation permutation :=
  ⟨endpointFrameUnmark population.snd, ⟨population.fst, population.snd.entrySelected, population.snd.exitSelected⟩⟩

def degreeEndpointFrameMarksToPair {permutation : LabelIso V V} (population : DegreeEndpointFrameMarkPopulation permutation) :
    DegreeEndpointPairFramePopulation permutation :=
  ⟨population.snd.val, ⟨population.fst.sourceOnly, population.fst.sinkOnly, population.fst.isolated,
    population.fst.sourceSinkDisjoint, population.fst.sourceIsolatedDisjoint, population.fst.sinkIsolatedDisjoint,
    population.snd.property.1, population.snd.property.2⟩⟩

theorem degree_endpoint_frame_marks_pair_inverse {permutation : LabelIso V V} (population : DegreeEndpointPairFramePopulation permutation) :
    degreeEndpointFrameMarksToPair (degreeEndpointPairFrameToMarks population) = population := by
  rcases population with ⟨pair, frame⟩
  cases frame
  rfl

theorem degree_endpoint_pair_frame_marks_inverse {permutation : LabelIso V V} (population : DegreeEndpointFrameMarkPopulation permutation) :
    degreeEndpointPairFrameToMarks (degreeEndpointFrameMarksToPair population) = population := by
  rcases population with ⟨frame, marks⟩
  cases frame
  rcases marks with ⟨pair, properties⟩
  rfl

def degreeEndpointPairFrameMarkLabels (permutation : LabelIso V V) :
    LabelIso (DegreeEndpointPairFramePopulation permutation) (DegreeEndpointFrameMarkPopulation permutation) where
  forward := degreeEndpointPairFrameToMarks
  backward := degreeEndpointFrameMarksToPair
  left_inverse := degree_endpoint_frame_marks_pair_inverse
  right_inverse := degree_endpoint_pair_frame_marks_inverse

noncomputable def degreeEndpointPairFramePopulationListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (DegreeEndpointPairFramePopulation permutation) :=
  sigmaListing (degreePermutationFixedPairListing vertices permutation)
    (fun pair => endpointRegionFrameListing vertices permutation pair.val.fst pair.val.snd)

noncomputable def degreeEndpointFrameMarkPopulationListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (DegreeEndpointFrameMarkPopulation permutation) :=
  sigmaListing (endpointUnmarkedFrameListing vertices permutation) (degreeEndpointRegionMarksListing vertices permutation)

theorem degree_endpoint_whole_pair_frame_marks_reindex (vertices : FiniteListing V) (permutation : LabelIso V V)
    (weight : DegreeEndpointFrameMarkPopulation permutation → Int) :
    ((degreeEndpointPairFramePopulationListing vertices permutation).elements.map
      (fun population => weight (degreeEndpointPairFrameToMarks population))).sum =
      ((degreeEndpointFrameMarkPopulationListing vertices permutation).elements.map weight).sum :=
  weighted_sum_relabel_integer _ _ (degreeEndpointPairFrameMarkLabels permutation) _ _ (fun _ => rfl)

noncomputable def degreeEndpointMarkedFrameNormalizedWeight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (population : DegreeEndpointFrameMarkPopulation permutation) : Int :=
  degreeEndpointNormalizedFrameCount (loops := loops) (degreeEndpointFrameMarksToPair population).snd vertices
    population.snd.val.property.1 population.snd.val.property.2

theorem degree_source_sink_entire_unpointed_frame_marks (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) :
    (finiteCardinality ⟨degreeSourceSinkPlainFixedGraphListing vertices permutation loops⟩ : Int) =
      ((endpointUnmarkedFrameListing vertices permutation).elements.map (fun frame =>
        ((degreeEndpointRegionMarksListing vertices permutation frame).elements.map (fun marks =>
          degreeEndpointMarkedFrameNormalizedWeight vertices permutation loops ⟨frame, marks⟩)).sum)).sum := by
  have reindex := degree_endpoint_whole_pair_frame_marks_reindex vertices permutation
    (degreeEndpointMarkedFrameNormalizedWeight vertices permutation loops)
  rw [degreeEndpointPairFramePopulationListing, weighted_sigma_sum_integer,
    degreeEndpointFrameMarkPopulationListing, weighted_sigma_sum_integer] at reindex
  have terms : ∀ pair : DegreePermutationFixedPair permutation, ∀ frame : EndpointRegionFrame permutation pair.val.fst pair.val.snd,
      degreeEndpointMarkedFrameNormalizedWeight vertices permutation loops (degreeEndpointPairFrameToMarks ⟨pair, frame⟩) =
        degreeEndpointNormalizedFrameCount (loops := loops) frame vertices pair.property.1 pair.property.2 := by
    intro pair frame
    cases frame
    rfl
  have rows := congrArg List.sum (List.map_congr_left (l := (degreePermutationFixedPairListing vertices permutation).elements)
    (fun pair _ => congrArg List.sum (List.map_congr_left
      (l := (endpointRegionFrameListing vertices permutation pair.val.fst pair.val.snd).elements)
      (fun frame _ => (terms pair frame).symm))))
  exact (degree_source_sink_entire_unpointed_normalized_frames vertices permutation loops).trans (rows.trans reindex)

end ReducibleFlow.Formal

