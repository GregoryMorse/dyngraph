module
public import EndpointIndependentSignedProducts

@[expose] public section

/-! The complete endpoint count over ALL invariant frames, with the positive
isolated Strong SET and the signed source/sink bundles factored through all
independent original graphs and both physical free-edge matrices. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def endpointSourceSinkSignedIndependentCount (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (source sink : InvariantPredicate permutation) : Int :=
  let restVertices := subtypeListing vertices (fun v => ¬ source.val v)
  let restPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)
  let restSink := endpointSinkInSourceComplement permutation source sink
  sccSourceDiscreteSignedCount (subtypeListing vertices source.val) (invariantSubsetPermutation permutation source) loops *
    (sccSourceDiscreteSignedCount (subtypeListing restVertices restSink.val) (invariantSubsetPermutation restPermutation restSink) loops *
      (finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing restVertices (fun v => ¬ restSink.val v))
        (sccSourceLoopFamily loops) (invariantSubsetPermutation restPermutation (complementInvariantPredicate restPermutation restSink))⟩ : Int) *
      (finiteCardinality ⟨invariantBipartiteEdgeListing (subtypeListing restVertices (fun v => ¬ restSink.val v))
        (subtypeListing restVertices restSink.val)
        (invariantSubsetPermutation restPermutation (complementInvariantPredicate restPermutation restSink))
        (invariantSubsetPermutation restPermutation restSink)⟩ : Int)) *
    (finiteCardinality ⟨invariantBipartiteEdgeListing (subtypeListing vertices source.val) (subtypeListing vertices (fun v => ¬ source.val v))
      (invariantSubsetPermutation permutation source) (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source))⟩ : Int)

theorem endpoint_source_sink_whole_signed_independent_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (source sink : InvariantPredicate permutation)
    (disjoint : ∀ v, source.val v → ¬ sink.val v) :
    ((endpointSourceSinkFixedGraphListing vertices permutation loops source sink).elements.map
      (endpointSourceSinkGraphSign vertices permutation loops source sink)).sum =
      endpointSourceSinkSignedIndependentCount vertices permutation loops source sink := by
  have whole := endpoint_source_sink_whole_signed_product vertices permutation loops source sink disjoint
  have sinkModel := endpoint_sink_whole_signed_product (subtypeListing vertices (fun v => ¬ source.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)) loops
    (endpointSinkInSourceComplement permutation source sink)
  exact whole.trans (congrArg (fun n : Int =>
    sccSourceDiscreteSignedCount (subtypeListing vertices source.val) (invariantSubsetPermutation permutation source) loops * n *
      (finiteCardinality ⟨invariantBipartiteEdgeListing (subtypeListing vertices source.val) (subtypeListing vertices (fun v => ¬ source.val v))
        (invariantSubsetPermutation permutation source) (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source))⟩ : Int)) sinkModel)

noncomputable def endpointFrameSignedIndependentCount (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) (frame : EndpointRegionFrame permutation entry exit) : Int :=
  (finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing vertices frame.isolated.val)
    (sccSourceDiscreteFamily loops) (invariantSubsetPermutation permutation frame.isolated)⟩ : Int) *
    endpointSourceSinkSignedIndependentCount (subtypeListing vertices (fun v => ¬ frame.isolated.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation frame.isolated)) loops
      (endpointSinkInSourceComplement permutation frame.isolated frame.sourceOnly)
      (endpointSinkInSourceComplement permutation frame.isolated frame.sinkOnly)

theorem endpoint_frame_whole_positive_isolated_signed_product (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) (frame : EndpointRegionFrame permutation entry exit) :
    ((endpointFourRegionFixedGraphListing vertices permutation loops frame.sourceOnly frame.sinkOnly frame.isolated).elements.map
      (endpointFrameGraphSign vertices permutation loops entry exit frame)).sum =
      (finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing vertices frame.isolated.val)
        (sccSourceDiscreteFamily loops) (invariantSubsetPermutation permutation frame.isolated)⟩ : Int) *
      (((endpointSourceSinkFixedGraphListing (subtypeListing vertices (fun v => ¬ frame.isolated.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation frame.isolated)) loops
        (endpointSinkInSourceComplement permutation frame.isolated frame.sourceOnly)
        (endpointSinkInSourceComplement permutation frame.isolated frame.sinkOnly)).elements.map
          (endpointSourceSinkGraphSign (subtypeListing vertices (fun v => ¬ frame.isolated.val v))
            (invariantSubsetPermutation permutation (complementInvariantPredicate permutation frame.isolated)) loops
            (endpointSinkInSourceComplement permutation frame.isolated frame.sourceOnly)
            (endpointSinkInSourceComplement permutation frame.isolated frame.sinkOnly))).sum) := by
  let one := rootedGraphInvariantListing (subtypeListing vertices frame.isolated.val) (sccSourceDiscreteFamily loops)
    (invariantSubsetPermutation permutation frame.isolated)
  let other := endpointSourceSinkFixedGraphListing (subtypeListing vertices (fun v => ¬ frame.isolated.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation frame.isolated)) loops
    (endpointSinkInSourceComplement permutation frame.isolated frame.sourceOnly)
    (endpointSinkInSourceComplement permutation frame.isolated frame.sinkOnly)
  let sign := endpointSourceSinkGraphSign (subtypeListing vertices (fun v => ¬ frame.isolated.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation frame.isolated)) loops
    (endpointSinkInSourceComplement permutation frame.isolated frame.sourceOnly)
    (endpointSinkInSourceComplement permutation frame.isolated frame.sinkOnly)
  have transported := weighted_sum_relabel_integer
    (endpointFourRegionFixedGraphListing vertices permutation loops frame.sourceOnly frame.sinkOnly frame.isolated)
    (endpointFourRegionDataListing vertices permutation loops frame.sourceOnly frame.sinkOnly frame.isolated)
    (endpointFourRegionLabels permutation loops frame.sourceOnly frame.sinkOnly frame.isolated
      frame.sourceIsolatedDisjoint frame.sinkIsolatedDisjoint)
    (endpointFrameGraphSign vertices permutation loops entry exit frame) (fun data => sign data.snd)
    (endpoint_frame_actual_restricted_sign vertices permutation loops entry exit frame)
  change _ = ((productListing one other).elements.map (fun data => sign data.snd)).sum at transported
  rw [weighted_product_sum_integer] at transported
  exact transported.trans ((finite_listing_constant_integer one ((other.elements.map sign).sum)).trans (Int.mul_comm _ _))

theorem endpoint_frame_whole_signed_independent_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) (frame : EndpointRegionFrame permutation entry exit) :
    ((endpointFourRegionFixedGraphListing vertices permutation loops frame.sourceOnly frame.sinkOnly frame.isolated).elements.map
      (endpointFrameGraphSign vertices permutation loops entry exit frame)).sum =
      endpointFrameSignedIndependentCount vertices permutation loops entry exit frame := by
  have whole := endpoint_frame_whole_positive_isolated_signed_product vertices permutation loops entry exit frame
  have restModel := endpoint_source_sink_whole_signed_independent_count (subtypeListing vertices (fun v => ¬ frame.isolated.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation frame.isolated)) loops
    (endpointSinkInSourceComplement permutation frame.isolated frame.sourceOnly)
    (endpointSinkInSourceComplement permutation frame.isolated frame.sinkOnly)
    (fun v one two => frame.sourceSinkDisjoint v.val one two)
  exact whole.trans (congrArg (fun n : Int =>
    (finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing vertices frame.isolated.val)
      (sccSourceDiscreteFamily loops) (invariantSubsetPermutation permutation frame.isolated)⟩ : Int) * n) restModel)

theorem endpoint_whole_fixed_graph_signed_independent_frames (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) (entryFixed : permutation.forward entry = entry) (exitFixed : permutation.forward exit = exit) :
    (finiteCardinality ⟨endpointFixedGraphListing vertices permutation loops entry exit⟩ : Int) =
      ((endpointRegionFrameListing vertices permutation entry exit).elements.map
        (endpointFrameSignedIndependentCount vertices permutation loops entry exit)).sum := by
  have whole := endpoint_whole_fixed_graph_signed_frame_count vertices permutation loops entry exit entryFixed exitFixed
  exact whole.trans (congrArg List.sum (List.map_congr_left
    (l := (endpointRegionFrameListing vertices permutation entry exit).elements) (fun frame _ =>
      endpoint_frame_whole_signed_independent_count vertices permutation loops entry exit frame)))

theorem endpoint_whole_distinct_pair_signed_independent_frames (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) :
    (finiteCardinality ⟨doublePointedEndpointFixedGraphListing vertices permutation loops⟩ : Int) =
      ((distinctPermutationFixedPairListing vertices permutation).elements.map (fun pair =>
        ((endpointRegionFrameListing vertices permutation pair.fst.val pair.snd.val.val).elements.map
          (endpointFrameSignedIndependentCount vertices permutation loops pair.fst.val pair.snd.val.val)).sum)).sum := by
  rw [double_pointed_endpoint_whole_fixed_pair_count]
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair _
  exact endpoint_whole_fixed_graph_signed_independent_frames vertices permutation loops pair.fst.val pair.snd.val.val
    pair.fst.property pair.snd.val.property

end ReducibleFlow.Formal

