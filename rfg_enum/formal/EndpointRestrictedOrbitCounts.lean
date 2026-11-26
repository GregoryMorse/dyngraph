module
public import EndpointFrameSignedCounts

@[expose] public section

/-! Actual SCC-orbit signs commute with nested complement restrictions.
Every nested subtype vertex is carried back to its original physical label. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem endpoint_selected_orbit_count_complement (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E)
    (excluded selected : InvariantPredicate permutation) (disjoint : ∀ v, excluded.val v → ¬ selected.val v) :
    endpointSelectedSccOrbitCount vertices permutation E invariant selected =
      endpointSelectedSccOrbitCount (subtypeListing vertices (fun v => ¬ excluded.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation excluded))
        (inducedRelation E (fun v => ¬ excluded.val v))
        (sccSourceInducedInvariant invariant (complementInvariantPredicate permutation excluded))
        (endpointSinkInSourceComplement permutation excluded selected) := by
  exact (scc_source_graph_orbit_count_iso
    (subtypeListing (subtypeListing vertices (fun v => ¬ excluded.val v)) (fun v => selected.val v.val))
    (subtypeListing vertices selected.val)
    (endpointSinkComplementGraphIso E excluded.val selected.val disjoint)
    (invariantSubsetPermutation
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation excluded))
      (endpointSinkInSourceComplement permutation excluded selected))
    (invariantSubsetPermutation permutation selected)
    (sccSourceInducedInvariant
      (sccSourceInducedInvariant invariant (complementInvariantPredicate permutation excluded))
      (endpointSinkInSourceComplement permutation excluded selected))
    (sccSourceInducedInvariant invariant selected)
    (endpoint_sink_complement_permutation_commutes permutation excluded selected disjoint)).symm

noncomputable def endpointSourceSinkGraphSign (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (source sink : InvariantPredicate permutation)
    (graph : EndpointSourceSinkFixedGraph permutation loops source sink) : Int :=
  AlternatingSign (endpointSelectedSccOrbitCount vertices permutation graph.val.val.val graph.val.property source) *
    AlternatingSign (endpointSelectedSccOrbitCount vertices permutation graph.val.val.val graph.val.property sink)

theorem endpoint_frame_actual_restricted_sign (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) (frame : EndpointRegionFrame permutation entry exit)
    (graph : EndpointFourRegionFixedGraph permutation loops frame.sourceOnly frame.sinkOnly frame.isolated) :
    endpointFrameGraphSign vertices permutation loops entry exit frame graph =
      endpointSourceSinkGraphSign (subtypeListing vertices (fun v => ¬ frame.isolated.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation frame.isolated)) loops
        (endpointSinkInSourceComplement permutation frame.isolated frame.sourceOnly)
        (endpointSinkInSourceComplement permutation frame.isolated frame.sinkOnly)
        (endpointFourRegionSplit frame.sourceIsolatedDisjoint frame.sinkIsolatedDisjoint graph).snd := by
  unfold endpointFrameGraphSign endpointSourceSinkGraphSign
  rw [endpoint_selected_orbit_count_complement vertices permutation graph.val.val.val graph.val.property
    frame.isolated frame.sourceOnly (fun v inside source => frame.sourceIsolatedDisjoint v source inside),
    endpoint_selected_orbit_count_complement vertices permutation graph.val.val.val graph.val.property
      frame.isolated frame.sinkOnly (fun v inside sink => frame.sinkIsolatedDisjoint v sink inside)]
  rfl

end ReducibleFlow.Formal

