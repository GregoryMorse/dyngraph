module
public import SccSignedCutProducts

@[expose] public section

/-! Full signed source-cut cancellation over the entire actual invariant
graph population, reindexed into every invariant subset and the exact
signed/internal, complement and free-cross factors. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem scc_source_empty_fixed_graph_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (empty : vertices.elements.length = 0) :
    (rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation).elements.length = 1 := by
  have absent : ∀ v : V, False := by
    intro v
    have member := vertices.complete v
    rw [List.length_eq_zero_iff.mp empty] at member
    cases member
  let graph : SccSourceFixedGraph permutation loops :=
    ⟨⟨fun _ _ => False, by cases loops <;> simp [sccSourceLoopFamily, Loopless]⟩, fun _ _ => Iff.rfl⟩
  let labels : LabelIso (SccSourceFixedGraph permutation loops) Unit := {
    forward := fun _ => ()
    backward := fun _ => graph
    left_inverse := fun _ => Subtype.ext (Subtype.ext (funext (fun a => False.elim (absent a))))
    right_inverse := fun _ => rfl }
  exact bijection_listing_length
    (rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation) unitListing
    labels.forward labels.backward labels.left_inverse labels.right_inverse


theorem scc_source_empty_discrete_signed_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (empty : vertices.elements.length = 0) :
    sccSourceDiscreteSignedCount vertices permutation loops = 1 := by
  have absent : ∀ v : V, False := by
    intro v
    have member := vertices.complete v
    rw [List.length_eq_zero_iff.mp empty] at member
    cases member
  let graph : {graph : {E : V → V → Prop // sccSourceDiscreteFamily loops E} //
      PermutationInvariant permutation graph.val} :=
    ⟨⟨fun _ _ => False, ⟨by cases loops <;> simp [sccSourceLoopFamily, Loopless],
      fun _ _ edge => False.elim edge⟩⟩, fun _ _ => Iff.rfl⟩
  let labels : LabelIso {graph : {E : V → V → Prop // sccSourceDiscreteFamily loops E} //
      PermutationInvariant permutation graph.val} Unit := {
    forward := fun _ => ()
    backward := fun _ => graph
    left_inverse := fun _ => Subtype.ext (Subtype.ext (funext (fun a => False.elim (absent a))))
    right_inverse := fun _ => rfl }
  have signs : ∀ E : V → V → Prop, ∀ invariant : PermutationInvariant permutation E,
      AlternatingSign (sccSourceGraphOrbitCount vertices permutation E invariant) = 1 := by
    intro E invariant
    have noOrbit : ∀ orbit : SccSourceOrbit permutation E invariant, False := by
      intro orbit
      induction orbit using Quotient.inductionOn with
      | h component => induction component using Quotient.inductionOn with | h v => exact absent v
    have noElements : (sccSourceOrbitListing vertices permutation E invariant).elements = [] := by
      cases same : (sccSourceOrbitListing vertices permutation E invariant).elements with
      | nil => rfl
      | cons orbit tail => exact False.elim (noOrbit orbit)
    change AlternatingSign (sccSourceOrbitListing vertices permutation E invariant).elements.length = 1
    rw [noElements]
    exact alternating_sign_zero
  have moved := weighted_sum_relabel_integer
    (rootedGraphInvariantListing vertices (sccSourceDiscreteFamily loops) permutation) unitListing labels
    (fun graph => AlternatingSign (sccSourceGraphOrbitCount vertices permutation graph.val.val graph.property))
    (fun _ => 1) (fun graph => signs graph.val.val graph.property)
  exact moved

theorem scc_source_whole_graph_population_unit (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) :
    ((sccSourceGraphCutPopulationListing vertices permutation loops).elements.map (fun population =>
      sccSourceCutOrbitSign vertices permutation population.fst.val.val population.fst.property population.snd)).sum =
      if vertices.elements.length = 0 then 1 else 0 := by
  let graphs := rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation
  have expanded := weighted_sigma_sum_integer graphs
    (fun graph => sccSourceInvariantCutListing vertices permutation graph.val.val)
    (fun population => sccSourceCutOrbitSign vertices permutation
      population.fst.val.val population.fst.property population.snd)
  have rows := congrArg List.sum (List.map_congr_left (l := graphs.elements)
    (fun graph _ => scc_source_cut_whole_unit vertices permutation graph.val.val graph.property))
  refine expanded.trans (rows.trans ?_)
  classical
  by_cases empty : vertices.elements.length = 0
  · rw [ite_eq_left empty]
    have ones := sum_map_nat_cast graphs.elements (fun _ => 1)
    rw [sum_map_constant, Nat.mul_one] at ones
    exact ones.trans (congrArg (fun n : Nat => (n : Int))
      (scc_source_empty_fixed_graph_count vertices permutation loops empty))
  · rw [ite_eq_right empty]
    exact sum_map_zero_integer graphs.elements

theorem scc_source_whole_selected_population_unit (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) :
    ((sccSourceSelectedGraphPopulationListing vertices permutation loops).elements.map
      (sccSourceSelectedGraphSign vertices permutation loops)).sum =
      if vertices.elements.length = 0 then 1 else 0 :=
  (scc_source_whole_graph_cut_reindex vertices permutation loops).symm.trans
    (scc_source_whole_graph_population_unit vertices permutation loops)

theorem scc_source_whole_subset_signed_product_unit (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) :
    ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
      sccSourceDiscreteSignedCount (subtypeListing vertices selected.val)
        (invariantSubsetPermutation permutation selected) loops *
      ((rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (sccSourceLoopFamily loops)
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.length : Int) *
      ((invariantBipartiteEdgeListing (subtypeListing vertices selected.val)
        (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation selected)
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.length : Int))).sum =
      if vertices.elements.length = 0 then 1 else 0 := by
  have expanded := weighted_sigma_sum_integer (invariantPredicateListing vertices permutation)
    (fun selected => rootedGraphInvariantListing vertices
      (GgfCutFamily selected.val (sccSourceDiscreteFamily loops) (sccSourceLoopFamily loops)) permutation)
    (sccSourceSelectedGraphSign vertices permutation loops)
  have products := congrArg List.sum (List.map_congr_left
    (l := (invariantPredicateListing vertices permutation).elements)
    (fun selected _ => scc_source_selected_whole_signed_product vertices permutation loops selected))
  exact products.symm.trans (expanded.symm.trans (scc_source_whole_selected_population_unit vertices permutation loops))


theorem scc_source_whole_subset_native_factor_unit {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool)
    (I J : InvariantPredicate permutation → Type)
    (leftCycles : ∀ selected, FiniteListing (I selected))
    (rightCycles : ∀ selected, FiniteListing (J selected))
    (leftSizes : ∀ selected, I selected → Nat)
    (leftPositive : ∀ selected i, 0 < leftSizes selected i)
    (rightSizes : ∀ selected, J selected → Nat)
    (rightPositive : ∀ selected i, 0 < rightSizes selected i)
    (leftAtlas : ∀ selected, PermutationCycleAtlas (invariantSubsetPermutation permutation selected)
      (leftSizes selected) (leftPositive selected))
    (rightAtlas : ∀ selected, PermutationCycleAtlas
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
      (rightSizes selected) (rightPositive selected)) :
    ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
      sccSourceDiscreteSignedCount (subtypeListing vertices selected.val)
        (invariantSubsetPermutation permutation selected) loops *
      (2 ^ unrestrictedGraphCycleExponent loops ((rightCycles selected).elements.map (rightSizes selected)) : Nat) *
      (2 ^ unrestrictedCycleCross ((leftCycles selected).elements.map (leftSizes selected))
        ((rightCycles selected).elements.map (rightSizes selected)) : Nat))).sum =
      if vertices.elements.length = 0 then 1 else 0 := by
  have expanded := weighted_sigma_sum_integer (invariantPredicateListing vertices permutation)
    (fun selected => rootedGraphInvariantListing vertices
      (GgfCutFamily selected.val (sccSourceDiscreteFamily loops) (sccSourceLoopFamily loops)) permutation)
    (sccSourceSelectedGraphSign vertices permutation loops)
  have products := congrArg List.sum (List.map_congr_left
    (l := (invariantPredicateListing vertices permutation).elements)
    (fun selected _ => scc_source_selected_whole_native_factors vertices permutation loops selected
      (leftCycles selected) (rightCycles selected) (leftSizes selected) (leftPositive selected)
      (rightSizes selected) (rightPositive selected) (leftAtlas selected) (rightAtlas selected)))
  exact products.symm.trans (expanded.symm.trans (scc_source_whole_selected_population_unit vertices permutation loops))

end ReducibleFlow.Formal

