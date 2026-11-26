module
public import SccSignedGraphCuts
public import AnchorMassVectorAssembly
public import UnrestrictedGraphFixedCounts

@[expose] public section

/-! The whole actual source-cut signed count factors into its signed
internal SCC-discrete graph count, unrestricted complement count, and
one genuine free invariant cross matrix. Both loop flags are preserved. -/
namespace ReducibleFlow.Formal

universe u w z
variable {V : Type u} {I : Type w} {J : Type z}

noncomputable def sccSourceDiscreteSignedCount (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) : Int :=
  ((rootedGraphInvariantListing vertices (sccSourceDiscreteFamily loops) permutation).elements.map
    (fun graph => AlternatingSign (sccSourceGraphOrbitCount vertices permutation graph.val.val graph.property))).sum

theorem scc_source_selected_whole_signed_product (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (selected : InvariantPredicate permutation) :
    ((rootedGraphInvariantListing vertices
      (GgfCutFamily selected.val (sccSourceDiscreteFamily loops) (sccSourceLoopFamily loops)) permutation).elements.map
      (fun graph => sccSourceSelectedGraphSign vertices permutation loops ⟨selected, graph⟩)).sum =
      sccSourceDiscreteSignedCount (subtypeListing vertices selected.val)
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
      (invariantSubsetPermutation permutation selected) graph.val.val graph.property)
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
    (fun graph => sccSourceSelectedGraphSign vertices permutation loops ⟨selected, graph⟩)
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

theorem scc_source_selected_whole_native_cross (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (selected : InvariantPredicate permutation)
    (leftCycles : FiniteListing I) (rightCycles : FiniteListing J)
    (leftSizes : I → Nat) (leftPositive : ∀ i, 0 < leftSizes i)
    (rightSizes : J → Nat) (rightPositive : ∀ i, 0 < rightSizes i)
    (leftAtlas : PermutationCycleAtlas (invariantSubsetPermutation permutation selected) leftSizes leftPositive)
    (rightAtlas : PermutationCycleAtlas
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) rightSizes rightPositive) :
    ((rootedGraphInvariantListing vertices
      (GgfCutFamily selected.val (sccSourceDiscreteFamily loops) (sccSourceLoopFamily loops)) permutation).elements.map
      (fun graph => sccSourceSelectedGraphSign vertices permutation loops ⟨selected, graph⟩)).sum =
      sccSourceDiscreteSignedCount (subtypeListing vertices selected.val)
        (invariantSubsetPermutation permutation selected) loops *
      ((rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (sccSourceLoopFamily loops)
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.length : Int) *
      (2 ^ unrestrictedCycleCross (leftCycles.elements.map leftSizes) (rightCycles.elements.map rightSizes) : Nat) := by
  rw [scc_source_selected_whole_signed_product]
  have counted := ggf_cross_fixed_matrix_count (subtypeListing vertices selected.val)
    (subtypeListing vertices (fun v => ¬ selected.val v))
    (invariantSubsetPermutation permutation selected)
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
    leftCycles rightCycles leftSizes leftPositive rightSizes rightPositive leftAtlas rightAtlas
  rw [counted]


theorem scc_source_selected_whole_native_factors {V I J : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (selected : InvariantPredicate permutation)
    (leftCycles : FiniteListing I) (rightCycles : FiniteListing J)
    (leftSizes : I → Nat) (leftPositive : ∀ i, 0 < leftSizes i)
    (rightSizes : J → Nat) (rightPositive : ∀ i, 0 < rightSizes i)
    (leftAtlas : PermutationCycleAtlas (invariantSubsetPermutation permutation selected) leftSizes leftPositive)
    (rightAtlas : PermutationCycleAtlas
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) rightSizes rightPositive) :
    ((rootedGraphInvariantListing vertices
      (GgfCutFamily selected.val (sccSourceDiscreteFamily loops) (sccSourceLoopFamily loops)) permutation).elements.map
      (fun graph => sccSourceSelectedGraphSign vertices permutation loops ⟨selected, graph⟩)).sum =
      sccSourceDiscreteSignedCount (subtypeListing vertices selected.val)
        (invariantSubsetPermutation permutation selected) loops *
      (2 ^ unrestrictedGraphCycleExponent loops (rightCycles.elements.map rightSizes) : Nat) *
      (2 ^ unrestrictedCycleCross (leftCycles.elements.map leftSizes) (rightCycles.elements.map rightSizes) : Nat) := by
  rw [scc_source_selected_whole_native_cross vertices permutation loops selected
    leftCycles rightCycles leftSizes leftPositive rightSizes rightPositive leftAtlas rightAtlas]
  have rightCount := unrestricted_graph_fixed_native_exponent
    (subtypeListing vertices (fun v => ¬ selected.val v)) loops
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
    rightCycles rightSizes rightPositive rightAtlas
  change (rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v))
    (sccSourceLoopFamily loops)
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.length = _ at rightCount
  rw [rightCount]

end ReducibleFlow.Formal

