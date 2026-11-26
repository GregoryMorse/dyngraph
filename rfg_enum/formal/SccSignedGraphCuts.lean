module
public import SccSourceCutLocalSign
public import GgfInvariantCutCounts
public import RetainedForestSieve

@[expose] public section

/-! Actual loop-preserving reindexing of every invariant graph/source-cut
pair. The signed left family is the literal disjoint union of nonempty
actual strong components, with its internal SCC-orbit sign. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def sccSourceLoopFamily (loops : Bool) (E : V → V → Prop) : Prop :=
  if loops then True else Loopless E

def sccSourceDiscreteFamily (loops : Bool) (E : V → V → Prop) : Prop :=
  sccSourceLoopFamily loops E ∧ SccDiscrete E

theorem scc_source_loop_family_cut_iff (loops : Bool) (E : V → V → Prop) (selected : V → Prop) :
    sccSourceLoopFamily loops E ↔
      sccSourceLoopFamily loops (inducedRelation E selected) ∧
      sccSourceLoopFamily loops (inducedRelation E (fun v => ¬ selected v)) := by
  classical
  cases loops with
  | true => simp [sccSourceLoopFamily]
  | false =>
    change Loopless E ↔ Loopless (inducedRelation E selected) ∧
      Loopless (inducedRelation E (fun v => ¬ selected v))
    constructor
    · intro noLoop
      exact ⟨fun a => noLoop a.val, fun a => noLoop a.val⟩
    · intro noLoop a
      by_cases member : selected a
      · exact noLoop.1 ⟨a, member⟩
      · exact noLoop.2 ⟨a, member⟩

abbrev SccSourceFixedGraph (permutation : LabelIso V V) (loops : Bool) :=
  {graph : {E : V → V → Prop // sccSourceLoopFamily loops E} // PermutationInvariant permutation graph.val}

abbrev SccSourceGraphCutPopulation (permutation : LabelIso V V) (loops : Bool) :=
  Sigma (fun graph : SccSourceFixedGraph permutation loops =>
    SccSourceInvariantCut permutation graph.val.val)

abbrev SccSourceSelectedGraphPopulation (permutation : LabelIso V V) (loops : Bool) :=
  Sigma (fun selected : InvariantPredicate permutation =>
    {graph : GgfCutGraph selected.val (sccSourceDiscreteFamily loops) (sccSourceLoopFamily loops) //
      PermutationInvariant permutation graph.val})

def sccSourceGraphCutToSelected {permutation : LabelIso V V} {loops : Bool}
    (population : SccSourceGraphCutPopulation permutation loops) :
    SccSourceSelectedGraphPopulation permutation loops := by
  let graph := population.fst
  let cut := population.snd
  have loopParts := (scc_source_loop_family_cut_iff loops graph.val.val cut.val.val).mp graph.val.property
  exact ⟨cut.val, ⟨⟨graph.val.val, ⟨⟨loopParts.1, cut.property.1⟩, loopParts.2, cut.property.2⟩⟩,
    graph.property⟩⟩

def sccSourceSelectedToGraphCut {permutation : LabelIso V V} {loops : Bool}
    (population : SccSourceSelectedGraphPopulation permutation loops) :
    SccSourceGraphCutPopulation permutation loops := by
  let selected := population.fst
  let graph := population.snd
  have loopWhole := (scc_source_loop_family_cut_iff loops graph.val.val selected.val).mpr
    ⟨graph.val.property.1.1, graph.val.property.2.1⟩
  exact ⟨⟨⟨graph.val.val, loopWhole⟩, graph.property⟩,
    ⟨selected, graph.val.property.1.2, graph.val.property.2.2⟩⟩

theorem scc_source_graph_cut_selected_roundtrip {permutation : LabelIso V V} {loops : Bool}
    (population : SccSourceGraphCutPopulation permutation loops) :
    sccSourceSelectedToGraphCut (sccSourceGraphCutToSelected population) = population := by
  cases population
  rfl

theorem scc_source_selected_graph_cut_roundtrip {permutation : LabelIso V V} {loops : Bool}
    (population : SccSourceSelectedGraphPopulation permutation loops) :
    sccSourceGraphCutToSelected (sccSourceSelectedToGraphCut population) = population := by
  cases population
  rfl

def sccSourceGraphCutSelectedLabels (permutation : LabelIso V V) (loops : Bool) :
    LabelIso (SccSourceGraphCutPopulation permutation loops) (SccSourceSelectedGraphPopulation permutation loops) where
  forward := sccSourceGraphCutToSelected
  backward := sccSourceSelectedToGraphCut
  left_inverse := scc_source_graph_cut_selected_roundtrip
  right_inverse := scc_source_selected_graph_cut_roundtrip

noncomputable def sccSourceGraphCutPopulationListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) :
    FiniteListing (SccSourceGraphCutPopulation permutation loops) :=
  sigmaListing (rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation)
    (fun graph => sccSourceInvariantCutListing vertices permutation graph.val.val)

noncomputable def sccSourceSelectedGraphPopulationListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) :
    FiniteListing (SccSourceSelectedGraphPopulation permutation loops) :=
  sigmaListing (invariantPredicateListing vertices permutation) (fun selected =>
    rootedGraphInvariantListing vertices
      (GgfCutFamily selected.val (sccSourceDiscreteFamily loops) (sccSourceLoopFamily loops)) permutation)

noncomputable def sccSourceSelectedGraphSign (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (population : SccSourceSelectedGraphPopulation permutation loops) : Int :=
  AlternatingSign (sccSourceGraphOrbitCount (subtypeListing vertices population.fst.val)
    (invariantSubsetPermutation permutation population.fst)
    (inducedRelation population.snd.val.val population.fst.val)
    (sccSourceInducedInvariant population.snd.property population.fst))

theorem scc_source_whole_graph_cut_reindex (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) :
    ((sccSourceGraphCutPopulationListing vertices permutation loops).elements.map (fun population =>
      sccSourceCutOrbitSign vertices permutation population.fst.val.val population.fst.property population.snd)).sum =
      ((sccSourceSelectedGraphPopulationListing vertices permutation loops).elements.map
        (sccSourceSelectedGraphSign vertices permutation loops)).sum :=
  weighted_sum_relabel_integer _ _ (sccSourceGraphCutSelectedLabels permutation loops) _ _
    (fun population => scc_source_cut_sign_is_internal vertices permutation
      population.fst.val.val population.fst.property population.snd)

end ReducibleFlow.Formal

