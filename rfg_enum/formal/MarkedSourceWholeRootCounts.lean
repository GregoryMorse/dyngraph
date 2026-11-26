module
public import MarkedSourceCutCancellation
public import SccSignedGraphCuts

@[expose] public section

/-! The WHOLE literal root-reachable fixed graph cardinality is the full
signed population of actual marked source cuts, both loops and FULL
arbitrary permutations fixing the entry. No native count model assumed. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev GeneralRootReachFixedGraph (permutation : LabelIso V V) (loops : Bool) (root : V) :=
  {graph : SccSourceFixedGraph permutation loops // Flow graph.val.val root}

noncomputable def generalRootReachFixedGraphListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (root : V) : FiniteListing (GeneralRootReachFixedGraph permutation loops root) :=
  subtypeListing (rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation) _

abbrev MarkedSourceGraphCutPopulation (permutation : LabelIso V V) (loops : Bool) (root : V) :=
  (graph : SccSourceFixedGraph permutation loops) × MarkedSccSourceCut permutation graph.val.val root

noncomputable def markedSourceGraphCutPopulationListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (root : V) : FiniteListing (MarkedSourceGraphCutPopulation permutation loops root) :=
  sigmaListing (rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation)
    (fun graph => markedSccSourceCutListing vertices permutation graph.val.val root)

noncomputable def markedSourceGraphCutPopulationSign (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (root : V) (population : MarkedSourceGraphCutPopulation permutation loops root) : Int :=
  markedSccSourceCutSign vertices permutation population.fst.val.val population.fst.property root population.snd

theorem marked_source_entire_root_reach_graph_cardinality (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (root : V) (fixed : permutation.forward root = root) :
    (finiteCardinality ⟨generalRootReachFixedGraphListing vertices permutation loops root⟩ : Int) =
      ((rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation).elements.map (fun graph =>
        ((markedSccSourceCutListing vertices permutation graph.val.val root).elements.map
          (markedSccSourceCutSign vertices permutation graph.val.val graph.property root)).sum)).sum := by
  classical
  let graphs := rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation
  have counted := weighted_subtype_sum_integer graphs (fun graph => Flow graph.val.val root) (fun _ => (1 : Int))
  have oneCount : ((generalRootReachFixedGraphListing vertices permutation loops root).elements.map (fun _ => (1 : Int))).sum =
      (finiteCardinality ⟨generalRootReachFixedGraphListing vertices permutation loops root⟩ : Int) := by
    rw [cardinality_from_listing _ (generalRootReachFixedGraphListing vertices permutation loops root)]
    simpa only [Int.natCast_one, sum_map_constant, Nat.mul_one] using
      (sum_map_nat_cast (generalRootReachFixedGraphListing vertices permutation loops root).elements (fun _ => 1))
  refine oneCount.symm.trans (counted.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  exact (marked_source_cut_whole_reach_indicator vertices permutation graph.val.val graph.property root fixed).symm

theorem marked_source_whole_cut_population_root_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (root : V) (fixed : permutation.forward root = root) :
    ((markedSourceGraphCutPopulationListing vertices permutation loops root).elements.map
      (markedSourceGraphCutPopulationSign vertices permutation loops root)).sum =
      (finiteCardinality ⟨generalRootReachFixedGraphListing vertices permutation loops root⟩ : Int) := by
  rw [markedSourceGraphCutPopulationListing, weighted_sigma_sum_integer]
  exact (marked_source_entire_root_reach_graph_cardinality vertices permutation loops root fixed).symm

end ReducibleFlow.Formal

