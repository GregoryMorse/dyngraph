module
public import EndpointFrameIndependentCounts

@[expose] public section

/-! Full endpoint/frame order exchange. Graph-independent unmarked frames
retain all three masks; the endpoints are genuine distinct fixed vertices. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

structure EndpointUnmarkedFrame (permutation : LabelIso V V) where
  sourceOnly : InvariantPredicate permutation
  sinkOnly : InvariantPredicate permutation
  isolated : InvariantPredicate permutation
  sourceSinkDisjoint : ∀ v, sourceOnly.val v → ¬ sinkOnly.val v
  sourceIsolatedDisjoint : ∀ v, sourceOnly.val v → ¬ isolated.val v
  sinkIsolatedDisjoint : ∀ v, sinkOnly.val v → ¬ isolated.val v

def endpointUnmarkedFrameKeyPredicate (permutation : LabelIso V V)
    (key : InvariantPredicate permutation × (InvariantPredicate permutation × InvariantPredicate permutation)) : Prop :=
  (∀ v, key.fst.val v → ¬ key.snd.fst.val v) ∧
  (∀ v, key.fst.val v → ¬ key.snd.snd.val v) ∧
  (∀ v, key.snd.fst.val v → ¬ key.snd.snd.val v)

def endpointUnmarkedFrameKeyLabels (permutation : LabelIso V V) :
    LabelIso (EndpointUnmarkedFrame permutation) {key // endpointUnmarkedFrameKeyPredicate permutation key} where
  forward frame := ⟨(frame.sourceOnly, frame.sinkOnly, frame.isolated), frame.sourceSinkDisjoint,
    frame.sourceIsolatedDisjoint, frame.sinkIsolatedDisjoint⟩
  backward key := ⟨key.val.fst, key.val.snd.fst, key.val.snd.snd, key.property.1, key.property.2.1, key.property.2.2⟩
  left_inverse := by intro frame; cases frame; rfl
  right_inverse := by intro key; apply Subtype.ext; rfl

noncomputable def endpointUnmarkedFrameListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (EndpointUnmarkedFrame permutation) :=
  listingViaLabels (endpointUnmarkedFrameKeyLabels permutation)
    (subtypeListing (productListing (invariantPredicateListing vertices permutation)
      (productListing (invariantPredicateListing vertices permutation) (invariantPredicateListing vertices permutation)))
      (endpointUnmarkedFrameKeyPredicate permutation))

def endpointFrameUnmark {permutation : LabelIso V V} {entry exit : V} (frame : EndpointRegionFrame permutation entry exit) :
    EndpointUnmarkedFrame permutation :=
  ⟨frame.sourceOnly, frame.sinkOnly, frame.isolated, frame.sourceSinkDisjoint, frame.sourceIsolatedDisjoint, frame.sinkIsolatedDisjoint⟩

abbrev EndpointRegionMarks {permutation : LabelIso V V} (frame : EndpointUnmarkedFrame permutation) :=
  {pair : DistinctPermutationFixedPair permutation //
    (frame.sourceOnly.val pair.fst.val ∨ frame.isolated.val pair.fst.val) ∧
    (frame.sinkOnly.val pair.snd.val.val ∨ frame.isolated.val pair.snd.val.val)}

noncomputable def endpointRegionMarksListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (frame : EndpointUnmarkedFrame permutation) : FiniteListing (EndpointRegionMarks frame) :=
  subtypeListing (distinctPermutationFixedPairListing vertices permutation) _

abbrev EndpointPairFramePopulation (permutation : LabelIso V V) :=
  (pair : DistinctPermutationFixedPair permutation) × EndpointRegionFrame permutation pair.fst.val pair.snd.val.val

abbrev EndpointFrameMarkPopulation (permutation : LabelIso V V) :=
  (frame : EndpointUnmarkedFrame permutation) × EndpointRegionMarks frame

def endpointPairFrameToMarks {permutation : LabelIso V V} (population : EndpointPairFramePopulation permutation) :
    EndpointFrameMarkPopulation permutation :=
  ⟨endpointFrameUnmark population.snd, ⟨population.fst, population.snd.entrySelected, population.snd.exitSelected⟩⟩

def endpointFrameMarksToPair {permutation : LabelIso V V} (population : EndpointFrameMarkPopulation permutation) :
    EndpointPairFramePopulation permutation :=
  ⟨population.snd.val, ⟨population.fst.sourceOnly, population.fst.sinkOnly, population.fst.isolated,
    population.fst.sourceSinkDisjoint, population.fst.sourceIsolatedDisjoint, population.fst.sinkIsolatedDisjoint,
    population.snd.property.1, population.snd.property.2⟩⟩

theorem endpoint_frame_marks_pair_inverse {permutation : LabelIso V V} (population : EndpointPairFramePopulation permutation) :
    endpointFrameMarksToPair (endpointPairFrameToMarks population) = population := by
  rcases population with ⟨pair, frame⟩
  cases frame
  rfl

theorem endpoint_pair_frame_marks_inverse {permutation : LabelIso V V} (population : EndpointFrameMarkPopulation permutation) :
    endpointPairFrameToMarks (endpointFrameMarksToPair population) = population := by
  rcases population with ⟨frame, marks⟩
  cases frame
  rcases marks with ⟨pair, properties⟩
  rfl

def endpointPairFrameMarkLabels (permutation : LabelIso V V) :
    LabelIso (EndpointPairFramePopulation permutation) (EndpointFrameMarkPopulation permutation) where
  forward := endpointPairFrameToMarks
  backward := endpointFrameMarksToPair
  left_inverse := endpoint_frame_marks_pair_inverse
  right_inverse := endpoint_pair_frame_marks_inverse

noncomputable def endpointPairFramePopulationListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (EndpointPairFramePopulation permutation) :=
  sigmaListing (distinctPermutationFixedPairListing vertices permutation)
    (fun pair => endpointRegionFrameListing vertices permutation pair.fst.val pair.snd.val.val)

noncomputable def endpointFrameMarkPopulationListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (EndpointFrameMarkPopulation permutation) :=
  sigmaListing (endpointUnmarkedFrameListing vertices permutation) (endpointRegionMarksListing vertices permutation)

noncomputable def endpointUnmarkedFrameIndependentCount (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (frame : EndpointUnmarkedFrame permutation) : Int :=
  (finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing vertices frame.isolated.val)
    (sccSourceDiscreteFamily loops) (invariantSubsetPermutation permutation frame.isolated)⟩ : Int) *
    endpointSourceSinkSignedIndependentCount (subtypeListing vertices (fun v => ¬ frame.isolated.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation frame.isolated)) loops
      (endpointSinkInSourceComplement permutation frame.isolated frame.sourceOnly)
      (endpointSinkInSourceComplement permutation frame.isolated frame.sinkOnly)

theorem endpoint_marked_frame_independent_count_unmarked (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) (frame : EndpointRegionFrame permutation entry exit) :
    endpointFrameSignedIndependentCount vertices permutation loops entry exit frame =
      endpointUnmarkedFrameIndependentCount vertices permutation loops (endpointFrameUnmark frame) := rfl

theorem endpoint_whole_pair_frame_marks_reindex (vertices : FiniteListing V) (permutation : LabelIso V V)
    (weight : EndpointFrameMarkPopulation permutation → Int) :
    ((endpointPairFramePopulationListing vertices permutation).elements.map
      (fun population => weight (endpointPairFrameToMarks population))).sum =
      ((endpointFrameMarkPopulationListing vertices permutation).elements.map weight).sum :=
  weighted_sum_relabel_integer _ _ (endpointPairFrameMarkLabels permutation) _ _ (fun _ => rfl)

theorem endpoint_whole_distinct_pair_unmarked_frame_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) :
    (finiteCardinality ⟨doublePointedEndpointFixedGraphListing vertices permutation loops⟩ : Int) =
      ((endpointUnmarkedFrameListing vertices permutation).elements.map (fun frame =>
        endpointUnmarkedFrameIndependentCount vertices permutation loops frame *
          (finiteCardinality ⟨endpointRegionMarksListing vertices permutation frame⟩ : Int))).sum := by
  have whole := endpoint_whole_distinct_pair_signed_independent_frames vertices permutation loops
  have reindex := endpoint_whole_pair_frame_marks_reindex vertices permutation
    (fun population => endpointUnmarkedFrameIndependentCount vertices permutation loops population.fst)
  rw [endpointPairFramePopulationListing, weighted_sigma_sum_integer,
    endpointFrameMarkPopulationListing, weighted_sigma_sum_integer] at reindex
  exact whole.trans (reindex.trans (congrArg List.sum (List.map_congr_left
    (l := (endpointUnmarkedFrameListing vertices permutation).elements) (fun frame _ =>
      finite_listing_constant_integer (endpointRegionMarksListing vertices permutation frame)
        (endpointUnmarkedFrameIndependentCount vertices permutation loops frame)))))

end ReducibleFlow.Formal

