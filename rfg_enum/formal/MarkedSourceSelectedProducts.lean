module
public import MarkedSourceWholeRootCounts
public import SccSignedCutProducts

@[expose] public section

/-! Actual whole rooted graph counts as EVERY root-containing invariant
source cut. Both outer graph/cut/selected inverse maps and complete signed
internal/complement/free-cross factorization are proved. -/
namespace ReducibleFlow.Formal

universe u w z
variable {V : Type u} {I : Type w} {J : Type z}

noncomputable def markedSourceDiscreteSignedCount (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) : Int :=
  ((rootedGraphInvariantListing vertices (sccSourceDiscreteFamily loops) permutation).elements.map
    (fun graph => AlternatingSign (sccSourceGraphOrbitCount vertices permutation graph.val.val graph.property - 1))).sum

noncomputable def markedSourceSelectedGraphSign (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (population : SccSourceSelectedGraphPopulation permutation loops) : Int :=
  AlternatingSign (sccSourceGraphOrbitCount (subtypeListing vertices population.fst.val)
    (invariantSubsetPermutation permutation population.fst)
    (inducedRelation population.snd.val.val population.fst.val)
    (sccSourceInducedInvariant population.snd.property population.fst) - 1)

abbrev RootContainingInvariantSubset (permutation : LabelIso V V) (root : V) :=
  {selected : InvariantPredicate permutation // selected.val root}

abbrev MarkedSourceSelectedPopulation (permutation : LabelIso V V) (loops : Bool) (root : V) :=
  (selected : RootContainingInvariantSubset permutation root) ×
    {graph : GgfCutGraph selected.val.val (sccSourceDiscreteFamily loops) (sccSourceLoopFamily loops) //
      PermutationInvariant permutation graph.val}

def markedSourceGraphCutToSelected {permutation : LabelIso V V} {loops : Bool} {root : V}
    (population : MarkedSourceGraphCutPopulation permutation loops root) : MarkedSourceSelectedPopulation permutation loops root :=
  let data := sccSourceGraphCutToSelected ⟨population.fst, population.snd.val⟩
  ⟨⟨data.fst, population.snd.property⟩, data.snd⟩

def markedSourceSelectedToGraphCut {permutation : LabelIso V V} {loops : Bool} {root : V}
    (population : MarkedSourceSelectedPopulation permutation loops root) : MarkedSourceGraphCutPopulation permutation loops root :=
  let data := sccSourceSelectedToGraphCut ⟨population.fst.val, population.snd⟩
  ⟨data.fst, ⟨data.snd, population.fst.property⟩⟩

theorem marked_source_graph_cut_selected_roundtrip {permutation : LabelIso V V} {loops : Bool} {root : V}
    (population : MarkedSourceGraphCutPopulation permutation loops root) :
    markedSourceSelectedToGraphCut (markedSourceGraphCutToSelected population) = population := by
  cases population
  rfl

theorem marked_source_selected_graph_cut_roundtrip {permutation : LabelIso V V} {loops : Bool} {root : V}
    (population : MarkedSourceSelectedPopulation permutation loops root) :
    markedSourceGraphCutToSelected (markedSourceSelectedToGraphCut population) = population := by
  cases population
  rfl

def markedSourceGraphCutSelectedLabels (permutation : LabelIso V V) (loops : Bool) (root : V) :
    LabelIso (MarkedSourceGraphCutPopulation permutation loops root) (MarkedSourceSelectedPopulation permutation loops root) where
  forward := markedSourceGraphCutToSelected
  backward := markedSourceSelectedToGraphCut
  left_inverse := marked_source_graph_cut_selected_roundtrip
  right_inverse := marked_source_selected_graph_cut_roundtrip

noncomputable def rootContainingInvariantSubsetListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (root : V) : FiniteListing (RootContainingInvariantSubset permutation root) :=
  subtypeListing (invariantPredicateListing vertices permutation) _

noncomputable def markedSourceSelectedPopulationListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (root : V) : FiniteListing (MarkedSourceSelectedPopulation permutation loops root) :=
  sigmaListing (rootContainingInvariantSubsetListing vertices permutation root) (fun selected =>
    rootedGraphInvariantListing vertices
      (GgfCutFamily selected.val.val (sccSourceDiscreteFamily loops) (sccSourceLoopFamily loops)) permutation)

theorem marked_source_whole_selected_reindex (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (root : V) :
    ((markedSourceGraphCutPopulationListing vertices permutation loops root).elements.map
      (markedSourceGraphCutPopulationSign vertices permutation loops root)).sum =
      ((markedSourceSelectedPopulationListing vertices permutation loops root).elements.map (fun population =>
        markedSourceSelectedGraphSign vertices permutation loops ⟨population.fst.val, population.snd⟩)).sum :=
  weighted_sum_relabel_integer _ _ (markedSourceGraphCutSelectedLabels permutation loops root) _ _ (fun _ => rfl)

theorem marked_source_selected_whole_signed_product (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (selected : InvariantPredicate permutation) :
    ((rootedGraphInvariantListing vertices
      (GgfCutFamily selected.val (sccSourceDiscreteFamily loops) (sccSourceLoopFamily loops)) permutation).elements.map
      (fun graph => markedSourceSelectedGraphSign vertices permutation loops ⟨selected, graph⟩)).sum =
      markedSourceDiscreteSignedCount (subtypeListing vertices selected.val)
        (invariantSubsetPermutation permutation selected) loops *
      ((rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (sccSourceLoopFamily loops)
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.length : Int) *
      ((invariantBipartiteEdgeListing (subtypeListing vertices selected.val)
        (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation selected)
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.length : Int) := by
  let left := rootedGraphInvariantListing (subtypeListing vertices selected.val)
    (sccSourceDiscreteFamily loops) (invariantSubsetPermutation permutation selected)
  let right := rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v))
    (sccSourceLoopFamily loops)
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
  let cross := invariantBipartiteEdgeListing (subtypeListing vertices selected.val)
    (subtypeListing vertices (fun v => ¬ selected.val v))
    (invariantSubsetPermutation permutation selected)
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
  let sign := fun graph : {graph : {E // sccSourceDiscreteFamily loops E} //
      PermutationInvariant (invariantSubsetPermutation permutation selected) graph.val} =>
    AlternatingSign (sccSourceGraphOrbitCount (subtypeListing vertices selected.val)
      (invariantSubsetPermutation permutation selected) graph.val.val graph.property - 1)
  let labels : LabelIso
      {graph : GgfCutGraph selected.val (sccSourceDiscreteFamily loops) (sccSourceLoopFamily loops) //
        PermutationInvariant permutation graph.val}
      (GgfInvariantCutData permutation selected (sccSourceDiscreteFamily loops) (sccSourceLoopFamily loops)) :=
    ⟨ggfInvariantCutSplit, ggfInvariantCutJoin,
      ggf_invariant_cut_join_split, ggf_invariant_cut_split_join⟩
  have transported := weighted_sum_relabel_integer
    (rootedGraphInvariantListing vertices
      (GgfCutFamily selected.val (sccSourceDiscreteFamily loops) (sccSourceLoopFamily loops)) permutation)
    (productListing left (productListing right cross)) labels
    (fun graph => markedSourceSelectedGraphSign vertices permutation loops ⟨selected, graph⟩)
    (fun data => sign data.fst) (fun _ => rfl)
  have expanded := weighted_product_sum_integer left (productListing right cross) (fun data => sign data.fst)
  have row : ∀ graph,
      ((productListing right cross).elements.map (fun _ => sign graph)).sum =
        sign graph * ((right.elements.length : Int) * (cross.elements.length : Int)) := by
    intro graph
    have constant : ∀ {A : Type u} (values : List A),
        (values.map (fun _ => sign graph)).sum = (values.length : Int) * sign graph := by
      intro A values
      induction values with
      | nil => simp
      | cons a values ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Int.natCast_add, Int.natCast_one, Int.add_mul]
        omega
    rw [constant]
    change ((listProduct right.elements cross.elements).length : Int) * sign graph = _
    rw [listProduct_length, Int.natCast_mul, Int.mul_comm]
  have rows := congrArg List.sum (List.map_congr_left (l := left.elements) (fun graph _ => row graph))
  exact transported.trans (expanded.trans (rows.trans (by
    rw [sum_map_mul_right_integer]
    exact (Int.mul_assoc _ _ _).symm)))

theorem marked_source_whole_root_graph_subset_product (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (root : V) (fixed : permutation.forward root = root) :
    (finiteCardinality ⟨generalRootReachFixedGraphListing vertices permutation loops root⟩ : Int) =
      ((rootContainingInvariantSubsetListing vertices permutation root).elements.map (fun selected : RootContainingInvariantSubset permutation root =>
        markedSourceDiscreteSignedCount (subtypeListing vertices selected.val.val)
          (invariantSubsetPermutation permutation selected.val) loops *
        ((rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val.val v))
          (sccSourceLoopFamily loops)
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))).elements.length : Int) *
        ((invariantBipartiteEdgeListing (subtypeListing vertices selected.val.val)
          (subtypeListing vertices (fun v => ¬ selected.val.val v))
          (invariantSubsetPermutation permutation selected.val)
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))).elements.length : Int))).sum := by
  have first := (marked_source_whole_cut_population_root_count vertices permutation loops root fixed).symm
  refine first.trans ((marked_source_whole_selected_reindex vertices permutation loops root).trans ?_)
  rw [markedSourceSelectedPopulationListing, weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact marked_source_selected_whole_signed_product vertices permutation loops selected.val

end ReducibleFlow.Formal

