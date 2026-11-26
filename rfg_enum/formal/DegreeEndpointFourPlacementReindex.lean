module
public import DegreeEndpointFrameMarkReindex

@[expose] public section

/-! BOTH full four-placement maps for the degree-zero source/sink
population. The isolated-isolated branch uses ALL ordered fixed pairs,
including coincidence. The complete original graph count is reindexed. -/
namespace ReducibleFlow.Formal

variable {V : Type}

abbrev DegreeEndpointPlacementData {permutation : LabelIso V V} (frame : EndpointUnmarkedFrame permutation) :=
  Sum (EndpointRegionFixedPoint permutation frame.sourceOnly × EndpointRegionFixedPoint permutation frame.sinkOnly)
    (Sum (EndpointRegionFixedPoint permutation frame.sourceOnly × EndpointRegionFixedPoint permutation frame.isolated)
      (Sum (EndpointRegionFixedPoint permutation frame.isolated × EndpointRegionFixedPoint permutation frame.sinkOnly)
        (DegreePermutationFixedPair (invariantSubsetPermutation permutation frame.isolated))))

def degreeEndpointRegionPair {permutation : LabelIso V V} {firstRegion secondRegion : InvariantPredicate permutation}
    (first : EndpointRegionFixedPoint permutation firstRegion) (second : EndpointRegionFixedPoint permutation secondRegion) :
    DegreePermutationFixedPair permutation :=
  ⟨(first.val.val, second.val.val), first.val.property, second.val.property⟩

def degreeEndpointMarksMerge {permutation : LabelIso V V} {frame : EndpointUnmarkedFrame permutation} :
    DegreeEndpointPlacementData frame → DegreeEndpointRegionMarks frame
  | .inl data => ⟨degreeEndpointRegionPair data.fst data.snd, Or.inl data.fst.property, Or.inl data.snd.property⟩
  | .inr (.inl data) => ⟨degreeEndpointRegionPair data.fst data.snd, Or.inl data.fst.property, Or.inr data.snd.property⟩
  | .inr (.inr (.inl data)) => ⟨degreeEndpointRegionPair data.fst data.snd, Or.inr data.fst.property, Or.inl data.snd.property⟩
  | .inr (.inr (.inr data)) =>
      ⟨⟨(data.val.fst.val, data.val.snd.val), congrArg Subtype.val data.property.1, congrArg Subtype.val data.property.2⟩,
        Or.inr data.val.fst.property, Or.inr data.val.snd.property⟩

noncomputable def degreeEndpointMarksSplit {permutation : LabelIso V V} {frame : EndpointUnmarkedFrame permutation}
    (marks : DegreeEndpointRegionMarks frame) : DegreeEndpointPlacementData frame := by
  classical
  exact if firstSource : frame.sourceOnly.val marks.val.val.fst then
    if secondSink : frame.sinkOnly.val marks.val.val.snd then
      .inl (⟨⟨marks.val.val.fst, marks.val.property.1⟩, firstSource⟩,
        ⟨⟨marks.val.val.snd, marks.val.property.2⟩, secondSink⟩)
    else .inr (.inl (⟨⟨marks.val.val.fst, marks.val.property.1⟩, firstSource⟩,
      ⟨⟨marks.val.val.snd, marks.val.property.2⟩, marks.property.2.resolve_left secondSink⟩))
  else if secondSink : frame.sinkOnly.val marks.val.val.snd then
    .inr (.inr (.inl (⟨⟨marks.val.val.fst, marks.val.property.1⟩, marks.property.1.resolve_left firstSource⟩,
      ⟨⟨marks.val.val.snd, marks.val.property.2⟩, secondSink⟩)))
  else
    .inr (.inr (.inr ⟨(⟨marks.val.val.fst, marks.property.1.resolve_left firstSource⟩,
      ⟨marks.val.val.snd, marks.property.2.resolve_left secondSink⟩),
      Subtype.ext marks.val.property.1, Subtype.ext marks.val.property.2⟩))

theorem degree_endpoint_marks_merge_split {permutation : LabelIso V V} {frame : EndpointUnmarkedFrame permutation}
    (marks : DegreeEndpointRegionMarks frame) : degreeEndpointMarksMerge (degreeEndpointMarksSplit marks) = marks := by
  classical
  unfold degreeEndpointMarksSplit
  split
  · split <;> apply Subtype.ext <;> rfl
  · split <;> apply Subtype.ext <;> rfl

theorem degree_endpoint_marks_split_merge {permutation : LabelIso V V} {frame : EndpointUnmarkedFrame permutation}
    (data : DegreeEndpointPlacementData frame) : degreeEndpointMarksSplit (degreeEndpointMarksMerge data) = data := by
  classical
  cases data with
  | inl data =>
    refine Eq.trans (dite_eq_left data.fst.property) ?_
    exact Eq.trans (dite_eq_left data.snd.property) rfl
  | inr data =>
    cases data with
    | inl data =>
      have notSink := fun member => frame.sinkIsolatedDisjoint data.snd.val.val member data.snd.property
      refine Eq.trans (dite_eq_left data.fst.property) ?_
      exact Eq.trans (dite_eq_right notSink) rfl
    | inr data =>
      cases data with
      | inl data =>
        have notSource := fun member => frame.sourceIsolatedDisjoint data.fst.val.val member data.fst.property
        refine Eq.trans (dite_eq_right notSource) ?_
        exact Eq.trans (dite_eq_left data.snd.property) rfl
      | inr data =>
        have notSource : ¬ frame.sourceOnly.val data.val.fst.val :=
          fun member => frame.sourceIsolatedDisjoint _ member data.val.fst.property
        have notSink : ¬ frame.sinkOnly.val data.val.snd.val :=
          fun member => frame.sinkIsolatedDisjoint _ member data.val.snd.property
        refine Eq.trans (dite_eq_right notSource) ?_
        exact Eq.trans (dite_eq_right notSink) rfl

noncomputable def degreeEndpointPlacementLabels (permutation : LabelIso V V) (frame : EndpointUnmarkedFrame permutation) :
    LabelIso (DegreeEndpointRegionMarks frame) (DegreeEndpointPlacementData frame) where
  forward := degreeEndpointMarksSplit
  backward := degreeEndpointMarksMerge
  left_inverse := degree_endpoint_marks_merge_split
  right_inverse := degree_endpoint_marks_split_merge

noncomputable def degreeEndpointPlacementDataListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (frame : EndpointUnmarkedFrame permutation) : FiniteListing (DegreeEndpointPlacementData frame) :=
  sumListing (productListing (endpointRegionFixedPointListing vertices permutation frame.sourceOnly)
    (endpointRegionFixedPointListing vertices permutation frame.sinkOnly))
    (sumListing (productListing (endpointRegionFixedPointListing vertices permutation frame.sourceOnly)
      (endpointRegionFixedPointListing vertices permutation frame.isolated))
      (sumListing (productListing (endpointRegionFixedPointListing vertices permutation frame.isolated)
        (endpointRegionFixedPointListing vertices permutation frame.sinkOnly))
        (degreePermutationFixedPairListing (subtypeListing vertices frame.isolated.val)
          (invariantSubsetPermutation permutation frame.isolated))))

theorem degree_endpoint_entire_four_placement_weighted_reindex (vertices : FiniteListing V) (permutation : LabelIso V V)
    (frame : EndpointUnmarkedFrame permutation) (weight : DegreeEndpointRegionMarks frame → Int) :
    ((degreeEndpointRegionMarksListing vertices permutation frame).elements.map weight).sum =
      ((degreeEndpointPlacementDataListing vertices permutation frame).elements.map
        (fun data => weight (degreeEndpointMarksMerge data))).sum :=
  weighted_sum_relabel_integer _ _ (degreeEndpointPlacementLabels permutation frame) _ _
    (fun marks => (congrArg weight (degree_endpoint_marks_merge_split marks)).symm)

noncomputable def degreeEndpointPlacementNormalizedWeight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (frame : EndpointUnmarkedFrame permutation) (data : DegreeEndpointPlacementData frame) : Int :=
  degreeEndpointMarkedFrameNormalizedWeight vertices permutation loops ⟨frame, degreeEndpointMarksMerge data⟩

theorem degree_source_sink_entire_unpointed_four_placements (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) :
    (finiteCardinality ⟨degreeSourceSinkPlainFixedGraphListing vertices permutation loops⟩ : Int) =
      ((endpointUnmarkedFrameListing vertices permutation).elements.map (fun frame =>
        ((degreeEndpointPlacementDataListing vertices permutation frame).elements.map
          (degreeEndpointPlacementNormalizedWeight vertices permutation loops frame)).sum)).sum := by
  rw [degree_source_sink_entire_unpointed_frame_marks vertices permutation loops]
  exact congrArg List.sum (List.map_congr_left (l := (endpointUnmarkedFrameListing vertices permutation).elements)
    (fun frame _ => degree_endpoint_entire_four_placement_weighted_reindex vertices permutation frame
      (fun marks => degreeEndpointMarkedFrameNormalizedWeight vertices permutation loops ⟨frame, marks⟩)))

end ReducibleFlow.Formal

