module
public import DoubleMarkedCutIndicators

@[expose] public section

/-! Entire literal two-endpoint graph count, at every finite permutation
and both loop conventions. Every source/sink cut pair is retained,
including invalid graphs and overlapping cuts which cancel in the full sum. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev EndpointFixedGraph (permutation : LabelIso V V) (loops : Bool) (entry exit : V) :=
  {graph : SccSourceFixedGraph permutation loops // EndpointReach graph.val.val entry exit}

noncomputable def endpointFixedGraphListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) : FiniteListing (EndpointFixedGraph permutation loops entry exit) :=
  subtypeListing (rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation) _

abbrev EndpointGraphCutPopulation (permutation : LabelIso V V) (loops : Bool) (entry exit : V) :=
  (graph : SccSourceFixedGraph permutation loops) × DoubleMarkedSccCuts permutation graph.val.val entry exit

noncomputable def endpointGraphCutPopulationListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) : FiniteListing (EndpointGraphCutPopulation permutation loops entry exit) :=
  sigmaListing (rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation)
    (fun graph => doubleMarkedSccCutListing vertices permutation graph.val.val entry exit)

noncomputable def endpointGraphCutPopulationSign (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) (population : EndpointGraphCutPopulation permutation loops entry exit) : Int :=
  doubleMarkedSccCutSign vertices permutation population.fst.val.val population.fst.property entry exit population.snd

theorem endpoint_entire_fixed_graph_signed_cut_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) (entryFixed : permutation.forward entry = entry)
    (exitFixed : permutation.forward exit = exit) :
    (finiteCardinality ⟨endpointFixedGraphListing vertices permutation loops entry exit⟩ : Int) =
      ((rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation).elements.map (fun graph =>
        ((doubleMarkedSccCutListing vertices permutation graph.val.val entry exit).elements.map
          (doubleMarkedSccCutSign vertices permutation graph.val.val graph.property entry exit)).sum)).sum := by
  classical
  let graphs := rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation
  have counted := weighted_subtype_sum_integer graphs (fun graph => EndpointReach graph.val.val entry exit) (fun _ => (1 : Int))
  have oneCount : ((endpointFixedGraphListing vertices permutation loops entry exit).elements.map (fun _ => (1 : Int))).sum =
      (finiteCardinality ⟨endpointFixedGraphListing vertices permutation loops entry exit⟩ : Int) := by
    rw [cardinality_from_listing _ (endpointFixedGraphListing vertices permutation loops entry exit)]
    simpa only [Int.natCast_one, sum_map_constant, Nat.mul_one] using
      (sum_map_nat_cast (endpointFixedGraphListing vertices permutation loops entry exit).elements (fun _ => 1))
  refine oneCount.symm.trans (counted.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  exact (double_marked_cut_whole_endpoint_indicator vertices permutation graph.val.val graph.property
    entry exit entryFixed exitFixed).symm

theorem endpoint_whole_cut_population_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) (entryFixed : permutation.forward entry = entry)
    (exitFixed : permutation.forward exit = exit) :
    ((endpointGraphCutPopulationListing vertices permutation loops entry exit).elements.map
      (endpointGraphCutPopulationSign vertices permutation loops entry exit)).sum =
      (finiteCardinality ⟨endpointFixedGraphListing vertices permutation loops entry exit⟩ : Int) := by
  rw [endpointGraphCutPopulationListing, weighted_sigma_sum_integer]
  exact (endpoint_entire_fixed_graph_signed_cut_count vertices permutation loops entry exit entryFixed exitFixed).symm

abbrev DoublePointedEndpointFixedGraph (permutation : LabelIso V V) (loops : Bool) :=
  (pair : DistinctPermutationFixedPair permutation) × EndpointFixedGraph permutation loops pair.fst.val pair.snd.val.val

noncomputable def doublePointedEndpointFixedGraphListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) : FiniteListing (DoublePointedEndpointFixedGraph permutation loops) :=
  sigmaListing (distinctPermutationFixedPairListing vertices permutation)
    (fun pair => endpointFixedGraphListing vertices permutation loops pair.fst.val pair.snd.val.val)

abbrev DoublePointedEndpointCutPopulation (permutation : LabelIso V V) (loops : Bool) :=
  (pair : DistinctPermutationFixedPair permutation) × EndpointGraphCutPopulation permutation loops pair.fst.val pair.snd.val.val

noncomputable def doublePointedEndpointCutPopulationListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) : FiniteListing (DoublePointedEndpointCutPopulation permutation loops) :=
  sigmaListing (distinctPermutationFixedPairListing vertices permutation)
    (fun pair => endpointGraphCutPopulationListing vertices permutation loops pair.fst.val pair.snd.val.val)

noncomputable def doublePointedEndpointCutPopulationSign (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (population : DoublePointedEndpointCutPopulation permutation loops) : Int :=
  endpointGraphCutPopulationSign vertices permutation loops population.fst.fst.val population.fst.snd.val.val population.snd

theorem double_pointed_endpoint_whole_fixed_pair_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) :
    (finiteCardinality ⟨doublePointedEndpointFixedGraphListing vertices permutation loops⟩ : Int) =
      ((distinctPermutationFixedPairListing vertices permutation).elements.map (fun pair =>
        (finiteCardinality ⟨endpointFixedGraphListing vertices permutation loops pair.fst.val pair.snd.val.val⟩ : Int))).sum := by
  rw [cardinality_sigma (distinctPermutationFixedPairListing vertices permutation)
    (fun pair => ⟨endpointFixedGraphListing vertices permutation loops pair.fst.val pair.snd.val.val⟩)]
  exact (sum_map_nat_cast _ _).symm

theorem double_pointed_endpoint_whole_signed_population_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) :
    ((doublePointedEndpointCutPopulationListing vertices permutation loops).elements.map
      (doublePointedEndpointCutPopulationSign vertices permutation loops)).sum =
      (finiteCardinality ⟨doublePointedEndpointFixedGraphListing vertices permutation loops⟩ : Int) := by
  rw [doublePointedEndpointCutPopulationListing, weighted_sigma_sum_integer,
    double_pointed_endpoint_whole_fixed_pair_count]
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair _
  exact endpoint_whole_cut_population_count vertices permutation loops pair.fst.val pair.snd.val.val
    pair.fst.property pair.snd.val.property

end ReducibleFlow.Formal

