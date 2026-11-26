module
public import DegreeSourceSinkFamilies

@[expose] public section

/-! Entire unpointed invariant graph population equals the complete sum over
actual fixed physical source/sink pairs, including the coincident singleton.
This supplies the original graph count for the cycle-index source. -/
namespace ReducibleFlow.Formal
variable {V : Type}

abbrev DegreeSourceSinkPlainFixedGraph (permutation : LabelIso V V) (loops : Bool) :=
  {graph : DegreeSourceSinkGraph V loops // PermutationInvariant permutation graph.val}

abbrev DegreeSourceSinkMarkedFixedGraph (permutation : LabelIso V V) (loops : Bool) :=
  {graph : DegreeSourceSinkMarkedGraph V loops // PermutationInvariant permutation graph.snd.val}

noncomputable def degreeSourceSinkFixedGraphMarkLabels (permutation : LabelIso V V) (loops : Bool) :
    LabelIso (DegreeSourceSinkMarkedFixedGraph permutation loops) (DegreeSourceSinkPlainFixedGraph permutation loops) where
  forward graph := ⟨degreeSourceSinkForget graph.val, graph.property⟩
  backward graph := ⟨degreeSourceSinkSelect graph.val, graph.property⟩
  left_inverse graph := Subtype.ext (degree_source_sink_select_forget graph.val)
  right_inverse graph := Subtype.ext (degree_source_sink_forget_select graph.val)

theorem degree_source_sink_invariant_endpoints_fixed {permutation : LabelIso V V} {loops : Bool}
    (graph : DegreeSourceSinkMarkedFixedGraph permutation loops) :
    permutation.forward graph.val.fst.fst = graph.val.fst.fst ∧ permutation.forward graph.val.fst.snd = graph.val.fst.snd := by
  let iso : GraphIso graph.val.snd.val graph.val.snd.val :=
    ⟨permutation.forward, permutation.backward, permutation.left_inverse, permutation.right_inverse, graph.property⟩
  have moved := (oeis_baseline_source_sink_isomorphism_iff iso).mp graph.val.snd.property.2
  exact ⟨oeis_baseline_global_source_unique moved.1 graph.val.snd.property.2.1,
    oeis_baseline_global_sink_unique moved.2 graph.val.snd.property.2.2⟩

abbrev DegreePermutationFixedPair (permutation : LabelIso V V) :=
  {pair : V × V // permutation.forward pair.fst = pair.fst ∧ permutation.forward pair.snd = pair.snd}

abbrev DegreeEndpointFixedGraph (permutation : LabelIso V V) (loops : Bool) (entry exit : V) :=
  {graph : SccSourceFixedGraph permutation loops // Source graph.val.val entry ∧ Sink graph.val.val exit ∧ EndpointReach graph.val.val entry exit}

abbrev DegreeSourceSinkFixedPairPopulation (permutation : LabelIso V V) (loops : Bool) :=
  (pair : DegreePermutationFixedPair permutation) × DegreeEndpointFixedGraph permutation loops pair.val.fst pair.val.snd

def degreeSourceSinkFixedPairLabels (permutation : LabelIso V V) (loops : Bool) :
    LabelIso (DegreeSourceSinkMarkedFixedGraph permutation loops) (DegreeSourceSinkFixedPairPopulation permutation loops) where
  forward graph := ⟨⟨graph.val.fst, degree_source_sink_invariant_endpoints_fixed graph⟩,
    ⟨⟨⟨graph.val.snd.val, graph.val.snd.property.1⟩, graph.property⟩,
      graph.val.snd.property.2.1.1, graph.val.snd.property.2.2.1,
      graph.val.snd.property.2.1.2, graph.val.snd.property.2.2.2⟩⟩
  backward data := ⟨⟨data.fst.val, data.snd.val.val.val, data.snd.val.val.property,
    ⟨data.snd.property.1, data.snd.property.2.2.1⟩, ⟨data.snd.property.2.1, data.snd.property.2.2.2⟩⟩,
    data.snd.val.property⟩
  left_inverse graph := Subtype.ext (degree_source_sink_marked_ext _ _ rfl rfl rfl)
  right_inverse := by
    rintro ⟨⟨⟨entry, exit⟩, fixed⟩, ⟨⟨⟨E, looped⟩, invariant⟩, degree⟩⟩
    rfl

noncomputable def degreeSourceSinkPlainFixedGraphListing (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    FiniteListing (DegreeSourceSinkPlainFixedGraph permutation loops) :=
  subtypeListing (degreeSourceSinkGraphListing vertices loops) (fun graph => PermutationInvariant permutation graph.val)

noncomputable def degreeSourceSinkMarkedFixedGraphListing (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    FiniteListing (DegreeSourceSinkMarkedFixedGraph permutation loops) :=
  subtypeListing (degreeSourceSinkMarkedGraphListing vertices loops) (fun graph => PermutationInvariant permutation graph.snd.val)

noncomputable def degreePermutationFixedPairListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (DegreePermutationFixedPair permutation) :=
  subtypeListing (productListing vertices vertices) (fun pair =>
    permutation.forward pair.fst = pair.fst ∧ permutation.forward pair.snd = pair.snd)

noncomputable def degreeEndpointFixedGraphListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) : FiniteListing (DegreeEndpointFixedGraph permutation loops entry exit) :=
  subtypeListing (rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation) _

noncomputable def degreeSourceSinkFixedPairPopulationListing (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    FiniteListing (DegreeSourceSinkFixedPairPopulation permutation loops) :=
  sigmaListing (degreePermutationFixedPairListing vertices permutation)
    (fun pair => degreeEndpointFixedGraphListing vertices permutation loops pair.val.fst pair.val.snd)

theorem degree_source_sink_entire_fixed_graph_mark_count (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    finiteCardinality ⟨degreeSourceSinkPlainFixedGraphListing vertices permutation loops⟩ =
      finiteCardinality ⟨degreeSourceSinkMarkedFixedGraphListing vertices permutation loops⟩ :=
  (cardinality_bijection ⟨degreeSourceSinkMarkedFixedGraphListing vertices permutation loops⟩
    ⟨degreeSourceSinkPlainFixedGraphListing vertices permutation loops⟩ (degreeSourceSinkFixedGraphMarkLabels permutation loops).forward
    (degreeSourceSinkFixedGraphMarkLabels permutation loops).backward
    (degreeSourceSinkFixedGraphMarkLabels permutation loops).left_inverse
    (degreeSourceSinkFixedGraphMarkLabels permutation loops).right_inverse).symm

theorem degree_source_sink_entire_fixed_pair_population_count (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    finiteCardinality ⟨degreeSourceSinkPlainFixedGraphListing vertices permutation loops⟩ =
      finiteCardinality ⟨degreeSourceSinkFixedPairPopulationListing vertices permutation loops⟩ := by
  rw [degree_source_sink_entire_fixed_graph_mark_count vertices permutation loops]
  exact cardinality_bijection _ _ (degreeSourceSinkFixedPairLabels permutation loops).forward
    (degreeSourceSinkFixedPairLabels permutation loops).backward (degreeSourceSinkFixedPairLabels permutation loops).left_inverse
    (degreeSourceSinkFixedPairLabels permutation loops).right_inverse

theorem degree_source_sink_complete_fixed_pair_sum (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    (finiteCardinality ⟨degreeSourceSinkPlainFixedGraphListing vertices permutation loops⟩ : Int) =
      ((degreePermutationFixedPairListing vertices permutation).elements.map (fun pair =>
        (finiteCardinality ⟨degreeEndpointFixedGraphListing vertices permutation loops pair.val.fst pair.val.snd⟩ : Int))).sum := by
  rw [degree_source_sink_entire_fixed_pair_population_count vertices permutation loops,
    cardinality_sigma (degreePermutationFixedPairListing vertices permutation)
      (fun pair => ⟨degreeEndpointFixedGraphListing vertices permutation loops pair.val.fst pair.val.snd⟩)]
  exact (sum_map_nat_cast _ _).symm

end ReducibleFlow.Formal

