module
public import DegreeSourceSinkFixedCounts

@[expose] public section

/-! Whole original degree-zero source/sink fixed-graph cardinality is the
complete signed double-marked SCC-cut population. ALL underlying graphs,
cut overlaps and invalid reachability cases are retained in the cancellation. -/
namespace ReducibleFlow.Formal
variable {V : Type}

noncomputable def degreeEndpointGraphCutSign (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) (population : EndpointGraphCutPopulation permutation loops entry exit) : Int := by
  classical
  exact if Source population.fst.val.val entry ∧ Sink population.fst.val.val exit then
    endpointGraphCutPopulationSign vertices permutation loops entry exit population else 0

theorem degree_endpoint_entire_fixed_graph_signed_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) (entryFixed : permutation.forward entry = entry) (exitFixed : permutation.forward exit = exit) :
    (finiteCardinality ⟨degreeEndpointFixedGraphListing vertices permutation loops entry exit⟩ : Int) =
      ((rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation).elements.map (fun graph =>
        @ite Int (Source graph.val.val entry ∧ Sink graph.val.val exit) (Classical.propDecidable _)
          ((doubleMarkedSccCutListing vertices permutation graph.val.val entry exit).elements.map
            (doubleMarkedSccCutSign vertices permutation graph.val.val graph.property entry exit)).sum 0)).sum := by
  classical
  let graphs := rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation
  have counted := weighted_subtype_sum_integer graphs
    (fun graph => Source graph.val.val entry ∧ Sink graph.val.val exit ∧ EndpointReach graph.val.val entry exit) (fun _ => (1 : Int))
  have oneCount : ((degreeEndpointFixedGraphListing vertices permutation loops entry exit).elements.map (fun _ => (1 : Int))).sum =
      (finiteCardinality ⟨degreeEndpointFixedGraphListing vertices permutation loops entry exit⟩ : Int) := by
    rw [cardinality_from_listing _ (degreeEndpointFixedGraphListing vertices permutation loops entry exit)]
    simpa only [Int.natCast_one, sum_map_constant, Nat.mul_one] using
      (sum_map_nat_cast (degreeEndpointFixedGraphListing vertices permutation loops entry exit).elements (fun _ => 1))
  refine oneCount.symm.trans (counted.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  rw [double_marked_cut_whole_endpoint_indicator vertices permutation graph.val.val graph.property entry exit entryFixed exitFixed]
  by_cases source : Source graph.val.val entry <;> by_cases sink : Sink graph.val.val exit <;>
    simp only [source, sink, true_and, false_and, and_false, ite_true, ite_false]

theorem degree_endpoint_entire_cut_population_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) (entryFixed : permutation.forward entry = entry) (exitFixed : permutation.forward exit = exit) :
    ((endpointGraphCutPopulationListing vertices permutation loops entry exit).elements.map
      (degreeEndpointGraphCutSign vertices permutation loops entry exit)).sum =
      (finiteCardinality ⟨degreeEndpointFixedGraphListing vertices permutation loops entry exit⟩ : Int) := by
  classical
  rw [endpointGraphCutPopulationListing, weighted_sigma_sum_integer,
    degree_endpoint_entire_fixed_graph_signed_count vertices permutation loops entry exit entryFixed exitFixed]
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  by_cases degrees : Source graph.val.val entry ∧ Sink graph.val.val exit
  · simp only [degreeEndpointGraphCutSign, endpointGraphCutPopulationSign, degrees, true_and, ite_true]
  · simp only [degreeEndpointGraphCutSign, degrees, ite_false]
    exact sum_map_zero_integer _

theorem degree_source_sink_entire_unpointed_signed_population (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    (finiteCardinality ⟨degreeSourceSinkPlainFixedGraphListing vertices permutation loops⟩ : Int) =
      ((degreePermutationFixedPairListing vertices permutation).elements.map (fun pair =>
        ((endpointGraphCutPopulationListing vertices permutation loops pair.val.fst pair.val.snd).elements.map
          (degreeEndpointGraphCutSign vertices permutation loops pair.val.fst pair.val.snd)).sum)).sum := by
  rw [degree_source_sink_complete_fixed_pair_sum vertices permutation loops]
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair _
  exact (degree_endpoint_entire_cut_population_count vertices permutation loops pair.val.fst pair.val.snd
    pair.property.1 pair.property.2).symm

end ReducibleFlow.Formal

