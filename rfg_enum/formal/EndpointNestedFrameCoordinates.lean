module
public import EndpointNestedDisjointSelections

@[expose] public section

/-! BOTH whole original frame/three nested invariant subset maps. All
isolated/source/sink/middle physical vertices and actual profile/count inputs
are preserved. The nested listing is COMPLETE at every permutation. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem endpoint_unmarked_frame_ext {permutation : LabelIso V V}
    (one two : EndpointUnmarkedFrame permutation) (sourceSame : one.sourceOnly = two.sourceOnly)
    (sinkSame : one.sinkOnly = two.sinkOnly) (isolatedSame : one.isolated = two.isolated) : one = two := by
  cases one
  cases two
  cases sourceSame
  cases sinkSame
  cases isolatedSame
  rfl

abbrev EndpointIsolatedDisjointFrame (permutation : LabelIso V V) :=
  (isolated : InvariantPredicate permutation) ×
    EndpointDisjointSelections (invariantSubsetPermutation permutation (complementInvariantPredicate permutation isolated))

def endpointIsolatedDisjointFrameSplit {permutation : LabelIso V V} (frame : EndpointUnmarkedFrame permutation) :
    EndpointIsolatedDisjointFrame permutation :=
  ⟨frame.isolated, ⟨endpointSinkInSourceComplement permutation frame.isolated frame.sourceOnly,
    endpointSinkInSourceComplement permutation frame.isolated frame.sinkOnly,
    fun v source sink => frame.sourceSinkDisjoint v.val source sink⟩⟩

def endpointIsolatedDisjointFrameJoin {permutation : LabelIso V V} (data : EndpointIsolatedDisjointFrame permutation) :
    EndpointUnmarkedFrame permutation :=
  ⟨endpointInvariantRegionExtend permutation (complementInvariantPredicate permutation data.fst) data.snd.first,
    endpointInvariantRegionExtend permutation (complementInvariantPredicate permutation data.fst) data.snd.second,
    data.fst, by
      rintro v ⟨first, firstEq, firstMember⟩ ⟨second, secondEq, secondMember⟩
      have same : first = second := Subtype.ext (firstEq.trans secondEq.symm)
      exact data.snd.disjoint first firstMember (same.symm ▸ secondMember),
    fun v member isolated => endpoint_invariant_region_extension_supported permutation
      (complementInvariantPredicate permutation data.fst) data.snd.first v member isolated,
    fun v member isolated => endpoint_invariant_region_extension_supported permutation
      (complementInvariantPredicate permutation data.fst) data.snd.second v member isolated⟩

theorem endpoint_isolated_disjoint_frame_join_split {permutation : LabelIso V V} (frame : EndpointUnmarkedFrame permutation) :
    endpointIsolatedDisjointFrameJoin (endpointIsolatedDisjointFrameSplit frame) = frame :=
  endpoint_unmarked_frame_ext _ _
    (endpoint_invariant_region_extend_restrict permutation (complementInvariantPredicate permutation frame.isolated) frame.sourceOnly
      (fun v source isolated => frame.sourceIsolatedDisjoint v source isolated))
    (endpoint_invariant_region_extend_restrict permutation (complementInvariantPredicate permutation frame.isolated) frame.sinkOnly
      (fun v sink isolated => frame.sinkIsolatedDisjoint v sink isolated)) rfl

theorem endpoint_isolated_disjoint_frame_split_join {permutation : LabelIso V V} (data : EndpointIsolatedDisjointFrame permutation) :
    endpointIsolatedDisjointFrameSplit (endpointIsolatedDisjointFrameJoin data) = data := by
  rcases data with ⟨isolated, regions⟩
  exact congrArg (Sigma.mk isolated) (endpoint_disjoint_selections_ext _ _
    (endpoint_invariant_region_restrict_extend permutation (complementInvariantPredicate permutation isolated) regions.first)
    (endpoint_invariant_region_restrict_extend permutation (complementInvariantPredicate permutation isolated) regions.second))

abbrev EndpointNestedInvariantFrame (permutation : LabelIso V V) :=
  (isolated : InvariantPredicate permutation) ×
    EndpointNestedDisjointSelections (invariantSubsetPermutation permutation (complementInvariantPredicate permutation isolated))

def endpointNestedFrameSplit {permutation : LabelIso V V} (frame : EndpointUnmarkedFrame permutation) :
    EndpointNestedInvariantFrame permutation :=
  let isolated := endpointIsolatedDisjointFrameSplit frame
  ⟨isolated.fst, endpointDisjointSelectionsSplit isolated.snd⟩

def endpointNestedFrameJoin {permutation : LabelIso V V} (data : EndpointNestedInvariantFrame permutation) :
    EndpointUnmarkedFrame permutation :=
  endpointIsolatedDisjointFrameJoin ⟨data.fst, endpointDisjointSelectionsJoin data.snd⟩

theorem endpoint_nested_frame_join_split {permutation : LabelIso V V} (frame : EndpointUnmarkedFrame permutation) :
    endpointNestedFrameJoin (endpointNestedFrameSplit frame) = frame :=
  (congrArg endpointIsolatedDisjointFrameJoin
    (congrArg (Sigma.mk frame.isolated)
      (endpoint_disjoint_selections_join_split (endpointIsolatedDisjointFrameSplit frame).snd))).trans
        (endpoint_isolated_disjoint_frame_join_split frame)

theorem endpoint_nested_frame_split_join {permutation : LabelIso V V} (data : EndpointNestedInvariantFrame permutation) :
    endpointNestedFrameSplit (endpointNestedFrameJoin data) = data := by
  rcases data with ⟨isolated, regions⟩
  have one := congrArg (fun actual : EndpointIsolatedDisjointFrame permutation =>
    (⟨actual.fst, endpointDisjointSelectionsSplit actual.snd⟩ : EndpointNestedInvariantFrame permutation))
      (endpoint_isolated_disjoint_frame_split_join ⟨isolated, endpointDisjointSelectionsJoin regions⟩)
  exact one.trans (congrArg (Sigma.mk isolated) (endpoint_disjoint_selections_split_join regions))

def endpointNestedFrameLabels (permutation : LabelIso V V) :
    LabelIso (EndpointUnmarkedFrame permutation) (EndpointNestedInvariantFrame permutation) where
  forward := endpointNestedFrameSplit
  backward := endpointNestedFrameJoin
  left_inverse := endpoint_nested_frame_join_split
  right_inverse := endpoint_nested_frame_split_join

noncomputable def endpointNestedInvariantFrameListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (EndpointNestedInvariantFrame permutation) :=
  sigmaListing (invariantPredicateListing vertices permutation) (fun isolated =>
    endpointNestedDisjointSelectionsListing (subtypeListing vertices (fun v => ¬ isolated.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation isolated)))

theorem endpoint_entire_nested_frame_weighted_reindex (vertices : FiniteListing V) (permutation : LabelIso V V)
    (weight : EndpointUnmarkedFrame permutation → Int) :
    ((endpointUnmarkedFrameListing vertices permutation).elements.map weight).sum =
      ((endpointNestedInvariantFrameListing vertices permutation).elements.map (fun data => weight (endpointNestedFrameJoin data))).sum :=
  weighted_sum_relabel_integer _ _ (endpointNestedFrameLabels permutation) _ _
    (fun frame => (congrArg weight (endpoint_nested_frame_join_split frame)).symm)

theorem endpoint_whole_distinct_pair_nested_profile_count {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) :
    (finiteCardinality ⟨doublePointedEndpointFixedGraphListing vertices permutation loops⟩ : Int) =
      ((endpointNestedInvariantFrameListing vertices permutation).elements.map (fun data =>
        endpointFrameProfileFactor loops (endpointActualFrameProfiles vertices permutation (endpointNestedFrameJoin data)) *
          (endpointFrameProfileMarkMultiplicity (endpointActualFrameProfiles vertices permutation (endpointNestedFrameJoin data)) : Int))).sum :=
  (endpoint_whole_distinct_pair_actual_profile_count vertices permutation loops).trans
    (endpoint_entire_nested_frame_weighted_reindex vertices permutation _)

end ReducibleFlow.Formal

