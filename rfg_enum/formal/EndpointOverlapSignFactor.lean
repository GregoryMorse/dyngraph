module
public import EndpointCutOrbitCounts

@[expose] public section

/-! Actual marked cut signs factor through the complete separated regions.
The isolated intersection occurs twice and has POSITIVE weight; all mark
placements and empty source/sink-only regions remain in the whole sum. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem endpoint_separated_source_orbit_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (entry exit : V)
    (data : EndpointSeparatedCuts permutation E entry exit) :
    endpointSelectedSccOrbitCount vertices permutation E invariant (doubleMarkedCutMerge data).fst.val.val =
      endpointSelectedSccOrbitCount vertices permutation E invariant data.sourceOnly +
        endpointSelectedSccOrbitCount vertices permutation E invariant data.isolated :=
  endpoint_source_cut_union_orbit_count vertices permutation E invariant data.sourceOnly data.isolated
    data.sourceCut data.isolatedSource data.sourceIsolatedDisjoint

theorem endpoint_separated_sink_orbit_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (entry exit : V)
    (data : EndpointSeparatedCuts permutation E entry exit) :
    endpointSelectedSccOrbitCount vertices permutation E invariant (doubleMarkedCutMerge data).snd.val.val =
      endpointSelectedSccOrbitCount vertices permutation E invariant data.sinkOnly +
        endpointSelectedSccOrbitCount vertices permutation E invariant data.isolated :=
  endpoint_sink_cut_union_orbit_count vertices permutation E invariant data.sinkOnly data.isolated
    data.sinkCut data.isolatedSink data.sinkIsolatedDisjoint

theorem endpoint_two_marked_orbit_signs (first second : Nat) (firstPositive : 0 < first) (secondPositive : 0 < second) :
    AlternatingSign (first - 1) * AlternatingSign (second - 1) = AlternatingSign first * AlternatingSign second := by
  have one : AlternatingSign first = -AlternatingSign (first - 1) :=
    (congrArg AlternatingSign (Nat.sub_add_cancel (by omega : 1 ≤ first))).symm.trans (alternating_sign_succ (first - 1))
  have two : AlternatingSign second = -AlternatingSign (second - 1) :=
    (congrArg AlternatingSign (Nat.sub_add_cancel (by omega : 1 ≤ second))).symm.trans (alternating_sign_succ (second - 1))
  rw [one, two, Int.neg_mul_neg]

noncomputable def endpointSeparatedCutSign (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (entry exit : V)
    (data : EndpointSeparatedCuts permutation E entry exit) : Int :=
  AlternatingSign (endpointSelectedSccOrbitCount vertices permutation E invariant data.sourceOnly) *
    AlternatingSign (endpointSelectedSccOrbitCount vertices permutation E invariant data.sinkOnly)

theorem endpoint_separated_actual_cut_sign_positive_intersection (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (entry exit : V)
    (data : EndpointSeparatedCuts permutation E entry exit) :
    doubleMarkedSccCutSign vertices permutation E invariant entry exit (doubleMarkedCutMerge data) =
      endpointSeparatedCutSign vertices permutation E invariant entry exit data := by
  let first := (doubleMarkedCutMerge data).fst
  let second := (doubleMarkedCutMerge data).snd
  have onePositive : 0 < endpointSelectedSccOrbitCount vertices permutation E invariant first.val.val := by
    change 0 < sccSourceGraphOrbitCount (subtypeListing vertices first.val.val.val)
      (invariantSubsetPermutation permutation first.val.val) (inducedRelation E first.val.val.val)
      (sccSourceInducedInvariant invariant first.val.val)
    rw [marked_source_internal_orbit_count vertices permutation E invariant entry first]
    omega
  have secondReversePositive : 0 < endpointSelectedSccOrbitCount vertices permutation (fun a b => E b a)
      (endpoint_reverse_invariant permutation E invariant) second.val.val := by
    change 0 < sccSourceGraphOrbitCount (subtypeListing vertices second.val.val.val)
      (invariantSubsetPermutation permutation second.val.val) (inducedRelation (fun a b => E b a) second.val.val.val)
      (sccSourceInducedInvariant (endpoint_reverse_invariant permutation E invariant) second.val.val)
    rw [marked_source_internal_orbit_count vertices permutation (fun a b => E b a)
      (endpoint_reverse_invariant permutation E invariant) exit second]
    omega
  have twoPositive : 0 < endpointSelectedSccOrbitCount vertices permutation E invariant second.val.val :=
    (endpoint_selected_scc_orbit_count_reverse vertices permutation E invariant second.val.val) ▸ secondReversePositive
  change AlternatingSign (endpointSelectedSccOrbitCount vertices permutation E invariant first.val.val - 1) *
    AlternatingSign (endpointSelectedSccOrbitCount vertices permutation (fun a b => E b a)
      (endpoint_reverse_invariant permutation E invariant) second.val.val - 1) = _
  rw [endpoint_selected_scc_orbit_count_reverse vertices permutation E invariant second.val.val,
    endpoint_two_marked_orbit_signs _ _ onePositive twoPositive]
  change AlternatingSign (endpointSelectedSccOrbitCount vertices permutation E invariant (doubleMarkedCutMerge data).fst.val.val) *
    AlternatingSign (endpointSelectedSccOrbitCount vertices permutation E invariant (doubleMarkedCutMerge data).snd.val.val) = _
  rw [endpoint_separated_source_orbit_count, endpoint_separated_sink_orbit_count, alternating_sign_add, alternating_sign_add]
  unfold endpointSeparatedCutSign
  calc
    _ = (AlternatingSign (endpointSelectedSccOrbitCount vertices permutation E invariant data.sourceOnly) *
      AlternatingSign (endpointSelectedSccOrbitCount vertices permutation E invariant data.sinkOnly)) *
        (AlternatingSign (endpointSelectedSccOrbitCount vertices permutation E invariant data.isolated) *
          AlternatingSign (endpointSelectedSccOrbitCount vertices permutation E invariant data.isolated)) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = _ := by rw [alternating_sign_square, Int.mul_one]

theorem endpoint_whole_separated_positive_intersection_indicator (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (entry exit : V)
    (entryFixed : permutation.forward entry = entry) (exitFixed : permutation.forward exit = exit) :
    ((endpointSeparatedCutListing vertices permutation E entry exit).elements.map
      (endpointSeparatedCutSign vertices permutation E invariant entry exit)).sum =
      @ite Int (EndpointReach E entry exit) (Classical.propDecidable _) 1 0 := by
  have rows := congrArg List.sum (List.map_congr_left
    (l := (endpointSeparatedCutListing vertices permutation E entry exit).elements) (fun data _ =>
      endpoint_separated_actual_cut_sign_positive_intersection vertices permutation E invariant entry exit data))
  exact rows.symm.trans (double_marked_cut_whole_separated_indicator vertices permutation E invariant entry exit entryFixed exitFixed)

theorem endpoint_whole_fixed_graph_positive_intersection_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) (entryFixed : permutation.forward entry = entry) (exitFixed : permutation.forward exit = exit) :
    (finiteCardinality ⟨endpointFixedGraphListing vertices permutation loops entry exit⟩ : Int) =
      ((rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation).elements.map (fun graph =>
        ((endpointSeparatedCutListing vertices permutation graph.val.val entry exit).elements.map
          (endpointSeparatedCutSign vertices permutation graph.val.val graph.property entry exit)).sum)).sum := by
  rw [endpoint_entire_fixed_graph_signed_cut_count vertices permutation loops entry exit entryFixed exitFixed]
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  exact (double_marked_cut_whole_endpoint_indicator vertices permutation graph.val.val graph.property entry exit entryFixed exitFixed).trans
    (endpoint_whole_separated_positive_intersection_indicator vertices permutation graph.val.val graph.property entry exit entryFixed exitFixed).symm

theorem endpoint_whole_distinct_pair_positive_intersection_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) :
    (finiteCardinality ⟨doublePointedEndpointFixedGraphListing vertices permutation loops⟩ : Int) =
      ((distinctPermutationFixedPairListing vertices permutation).elements.map (fun pair =>
        ((rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation).elements.map (fun graph =>
          ((endpointSeparatedCutListing vertices permutation graph.val.val pair.fst.val pair.snd.val.val).elements.map
            (endpointSeparatedCutSign vertices permutation graph.val.val graph.property pair.fst.val pair.snd.val.val)).sum)).sum)).sum := by
  rw [double_pointed_endpoint_whole_fixed_pair_count]
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair _
  exact endpoint_whole_fixed_graph_positive_intersection_count vertices permutation loops pair.fst.val pair.snd.val.val
    pair.fst.property pair.snd.val.property

end ReducibleFlow.Formal

