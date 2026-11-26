module
public import FlatMarkedReturnCoreCode

@[expose] public section

/-! Whole physical FSP1core factor count, with only-R return choices deferred.
No replacement of the original whole Is/M completion statement. -/
namespace ReducibleFlow.Formal
universe u
open Classical

abbrev FlatMarkedReturnFreeCell {V : Type u} (E : V → V → Prop) (r : V) :=
  {a : V // ¬ Sink E a ∧ ¬ OnlyOutputNeighbor E r a}

def flatMarkedDeferredReturnToBits {V : Type u} (E : V → V → Prop) (r : V)
    (returns : FlatMarkedDeferredReturnPredicate E r) : FlatMarkedReturnFreeCell E r → Prop :=
  fun a => returns.val.val a.val

def flatMarkedDeferredReturnFromBits {V : Type u} (E : V → V → Prop) (r : V)
    (bits : FlatMarkedReturnFreeCell E r → Prop) : FlatMarkedDeferredReturnPredicate E r := by
  let chosen := fun a => Sink E a ∨ ∃ u : FlatMarkedReturnFreeCell E r, u.val = a ∧ bits u
  refine ⟨⟨chosen, fun a sink => Or.inl sink⟩, ?_⟩
  intro a only picked
  rcases picked with sink | ⟨b, same, _⟩
  · exact sink r only.1
  · exact b.property.2 (same.symm ▸ only)

theorem flat_marked_deferred_return_bits_return {V : Type u} (E : V → V → Prop) (r : V)
    (returns : FlatMarkedDeferredReturnPredicate E r) :
    flatMarkedDeferredReturnFromBits E r (flatMarkedDeferredReturnToBits E r returns) = returns := by
  apply Subtype.ext
  apply Subtype.ext
  funext a
  apply propext
  constructor
  · rintro (sink | ⟨b, same, picked⟩)
    · exact returns.val.property a sink
    · exact same ▸ picked
  · intro picked
    by_cases sink : Sink E a
    · exact Or.inl sink
    · have notOnly : ¬ OnlyOutputNeighbor E r a := fun only => returns.property a only picked
      exact Or.inr ⟨⟨a, sink, notOnly⟩, rfl, picked⟩

theorem flat_marked_deferred_bits_return_bits {V : Type u} (E : V → V → Prop) (r : V)
    (bits : FlatMarkedReturnFreeCell E r → Prop) :
    flatMarkedDeferredReturnToBits E r (flatMarkedDeferredReturnFromBits E r bits) = bits := by
  funext a
  apply propext
  constructor
  · rintro (sink | ⟨b, same, picked⟩)
    · exact False.elim (a.property.1 sink)
    · exact (Subtype.ext same : b = a) ▸ picked
  · intro picked
    exact Or.inr ⟨a, rfl, picked⟩

public theorem fmm_return_free_size {V : Type u} (labels : List V) (E : V → V → Prop) (r : V) :
    selectionSize labels (fun a => ¬ Sink E a ∧ ¬ OnlyOutputNeighbor E r a) +
      selectionSize labels (Sink E) + selectionSize labels (OnlyOutputNeighbor E r) = labels.length := by
  induction labels with
  | nil => rfl
  | cons a rest ih =>
    by_cases sink : Sink E a
    · have notOnly : ¬ OnlyOutputNeighbor E r a := fun only => sink r only.1
      simp [selectionSize, sink, notOnly] at ih ⊢
      omega
    · by_cases only : OnlyOutputNeighbor E r a <;> simp [selectionSize, sink, only] at ih ⊢ <;> omega

theorem flat_marked_deferred_return_count {V : Type u} (vertices : FiniteListing V) (E : V → V → Prop) (r : V) :
    finiteCardinality ⟨flatMarkedDeferredReturnListing vertices E r⟩ =
      2 ^ (vertices.elements.length - selectionSize vertices.elements (Sink E) - graphMonopolyCount vertices E r) := by
  let free := subtypeListing vertices (fun a => ¬ Sink E a ∧ ¬ OnlyOutputNeighbor E r a)
  let listing := predicateListing free.elements free.complete
  rw [cardinality_bijection _ ⟨listing⟩ (flatMarkedDeferredReturnToBits E r)
    (flatMarkedDeferredReturnFromBits E r) (flat_marked_deferred_return_bits_return E r)
    (flat_marked_deferred_bits_return_bits E r), cardinality_predicates free, selection_size_listing]
  have size := fmm_return_free_size vertices.elements E r
  unfold graphMonopolyCount
  congr 1
  omega

theorem flat_marked_return_core_WHOLE_original_product_count {V : Type u}
    (vertices : FiniteListing V) (r : V) :
    finiteCardinality ⟨flatMarkedReturnCoreGraphListing vertices r⟩ =
      ((markedSinkDAGListing vertices r).elements.map (fun dag =>
        2 ^ (vertices.elements.length - selectionSize vertices.elements (Source dag.val.val)) *
          2 ^ (vertices.elements.length - selectionSize vertices.elements (Sink dag.val.val) -
            graphMonopolyCount vertices dag.val.val r))).sum := by
  rw [flat_marked_return_core_WHOLE_graph_code_count vertices r]
  have total := cardinality_sigma (markedSinkDAGListing vertices r)
    (fun dag => ⟨productListing (coverPredicateListing vertices (Source dag.val.val))
      (flatMarkedDeferredReturnListing vertices dag.val.val r)⟩) ⟨flatMarkedReturnCoreCodeListing vertices r⟩
  apply total.trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro dag _
  rw [cardinality_product ⟨coverPredicateListing vertices (Source dag.val.val)⟩
    ⟨flatMarkedDeferredReturnListing vertices dag.val.val r⟩,
    cover_predicate_count vertices (Source dag.val.val), flat_marked_deferred_return_count vertices dag.val.val r]

theorem flat_marked_return_core_FSP1_weight_total {V : Type u} (vertices : FiniteListing V) (r : V)
    (dag : MarkedSinkDAG V r) (c : Nat) (size : vertices.elements.length = c - 1) :
    standaloneValidHeaderFMMReturnCoreWeight c
      (selectionSize vertices.elements (Source dag.val.val), selectionSize vertices.elements (Sink dag.val.val),
        graphInDegree vertices dag.val.val r, graphMonopolyCount vertices dag.val.val r) (fun _ => 1) =
      ((2 ^ (vertices.elements.length - selectionSize vertices.elements (Source dag.val.val)) *
        2 ^ (vertices.elements.length - selectionSize vertices.elements (Sink dag.val.val) -
          graphMonopolyCount vertices dag.val.val r) : Nat) : Int) := by
  unfold standaloneValidHeaderFMMReturnCoreWeight
  dsimp only
  rw [← size]
  by_cases source : graphInDegree vertices dag.val.val r = 0
  · rw [ite_eq_left source, Int.mul_one, Int.natCast_mul]
    exact Int.mul_comm _ _
  · rw [ite_eq_right source]
    have strict : selectionSize vertices.elements (Source dag.val.val) < vertices.elements.length := by
      have bound := selection_size_bound vertices.elements (Source dag.val.val)
      by_cases strict : selectionSize vertices.elements (Source dag.val.val) < vertices.elements.length
      · exact strict
      · have full : selectionSize vertices.elements (Source dag.val.val) = vertices.elements.length := by omega
        have markSource := (selection_size_full_iff vertices (Source dag.val.val)).mp full r
        exact False.elim (source ((graph_in_degree_zero_iff_source vertices dag.val.val r).mpr markSource))
    have width : vertices.elements.length - selectionSize vertices.elements (Source dag.val.val) - 1 + 1 =
        vertices.elements.length - selectionSize vertices.elements (Source dag.val.val) := by omega
    have power : (2 ^ (vertices.elements.length - selectionSize vertices.elements (Source dag.val.val)) : Nat) =
        2 ^ (vertices.elements.length - selectionSize vertices.elements (Source dag.val.val) - 1) * 2 := by
      rw [← width, Nat.pow_succ]
      simp only [Nat.add_sub_cancel]
    rw [power, Int.natCast_mul, Int.natCast_mul]
    simp only [Int.mul_left_comm, Int.mul_comm]
    rfl

theorem flat_marked_return_core_FSP1_WHOLE_original_count {Other : Type} {V : Type}
    (vertices : FiniteListing V) (r : V) (c : Nat) (size : vertices.elements.length = c - 1)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (valid : StandaloneValidHeaderFMMSharedM3Models cache) :
    weightedTableObservation (standaloneValidHeaderFMMReturnCoreQuery c cache).1 (fun _ => 1) =
      (finiteCardinality ⟨flatMarkedReturnCoreGraphListing vertices r⟩ : Int) := by
  rw [standalone_valid_header_fmm_return_core_query_original_dag_weight c vertices r size cache valid,
    flat_marked_return_core_WHOLE_original_product_count vertices r, ← sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro dag _
  exact flat_marked_return_core_FSP1_weight_total vertices r dag c size

end ReducibleFlow.Formal

