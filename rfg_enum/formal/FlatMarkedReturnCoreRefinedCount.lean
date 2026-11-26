module
public import FlatMarkedReturnCoreProductCount
public import FlatMarkedConePortalBitCount

@[expose] public section

/-! Full-q/only-R fibers for the literal FSP1core family. The existing
pointed cover count is reused; only-R completion remains in Is/M. -/
namespace ReducibleFlow.Formal
universe u
open Classical

noncomputable def flatMarkedReturnCoreCodeKey {V : Type u} (vertices : FiniteListing V) (r : V)
    (code : FlatMarkedReturnCoreCode V r) : Nat × Nat :=
  (graphInDegree vertices code.1.val.val r + (if code.2.1.val r then 1 else 0),
    graphMonopolyCount vertices code.1.val.val r)

noncomputable def flatMarkedReturnCoreGraphKey {V : Type u} (vertices : FiniteListing V) (r : V)
    (graph : FlatMarkedReturnCoreGraph V r) : Nat × Nat :=
  (graphInDegree (optionListing vertices) graph.val.val (some r),
    graphMonopolyCount vertices (graphOldRelation graph.val) r)

theorem flat_marked_return_core_physical_key {V : Type u} (vertices : FiniteListing V) (r : V)
    (code : FlatMarkedReturnCoreCode V r) :
    flatMarkedReturnCoreGraphKey vertices r (flatMarkedReturnCoreCodeToGraph vertices r code) =
      flatMarkedReturnCoreCodeKey vertices r code := by
  unfold flatMarkedReturnCoreGraphKey flatMarkedReturnCoreCodeKey
  rw [flat_marked_return_core_physical_full_indegree]
  rw [Nat.add_comm]
  rfl

theorem flat_marked_return_core_code_weighted_count {V : Type u} (vertices : FiniteListing V) (r : V)
    (c : Nat) (size : vertices.elements.length = c - 1) (observe : Nat × Nat → Int) :
    ((flatMarkedReturnCoreCodeListing vertices r).elements.map (fun code =>
      observe (flatMarkedReturnCoreCodeKey vertices r code))).sum =
      ((markedSinkDAGListing vertices r).elements.map (fun dag => standaloneValidHeaderFMMReturnCoreWeight c
        (selectionSize vertices.elements (Source dag.val.val), selectionSize vertices.elements (Sink dag.val.val),
          graphInDegree vertices dag.val.val r, graphMonopolyCount vertices dag.val.val r) observe)).sum := by
  unfold flatMarkedReturnCoreCodeListing
  rw [weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro dag _
  rw [weighted_product_sum_integer]
  change ((coverPredicateListing vertices (Source dag.val.val)).elements.map (fun shoot =>
    ((flatMarkedDeferredReturnListing vertices dag.val.val r).elements.map (fun _ =>
      observe (graphInDegree vertices dag.val.val r + (if shoot.val r then 1 else 0),
        graphMonopolyCount vertices dag.val.val r))).sum)).sum = _
  have constant (shoot : CoverPredicate (Source dag.val.val)) :
      ((flatMarkedDeferredReturnListing vertices dag.val.val r).elements.map (fun _ =>
        observe (graphInDegree vertices dag.val.val r + (if shoot.val r then 1 else 0),
          graphMonopolyCount vertices dag.val.val r))).sum =
      (2 ^ (vertices.elements.length - selectionSize vertices.elements (Sink dag.val.val) -
        graphMonopolyCount vertices dag.val.val r) : Nat) *
        observe (graphInDegree vertices dag.val.val r + (if shoot.val r then 1 else 0),
          graphMonopolyCount vertices dag.val.val r) := by
    rw [finite_listing_constant_integer, flat_marked_deferred_return_count vertices dag.val.val r]
    exact Int.mul_comm _ _
  have all := congrArg List.sum (List.map_congr_left (l := (coverPredicateListing vertices (Source dag.val.val)).elements)
    (fun shoot _ => constant shoot))
  rw [all, sum_map_mul_left_integer]
  unfold standaloneValidHeaderFMMReturnCoreWeight
  dsimp only
  rw [← size]
  apply congrArg (fun value : Int => (2 ^ (vertices.elements.length - selectionSize vertices.elements
    (Sink dag.val.val) - graphMonopolyCount vertices dag.val.val r) : Nat) * value)
  by_cases source : graphInDegree vertices dag.val.val r = 0
  · rw [ite_eq_left source]
    have markSource := (graph_in_degree_zero_iff_source vertices dag.val.val r).mp source
    have weights : (fun shoot : CoverPredicate (Source dag.val.val) =>
        observe (graphInDegree vertices dag.val.val r + (if shoot.val r then 1 else 0), graphMonopolyCount vertices dag.val.val r)) =
        (fun _ => observe (1, graphMonopolyCount vertices dag.val.val r)) := by
      funext shoot
      rw [source, ite_eq_left (shoot.property r markSource), Nat.zero_add]
    rw [weights, finite_listing_constant_integer, cover_predicate_count vertices (Source dag.val.val)]
    exact Int.mul_comm _ _
  · rw [ite_eq_right source]
    have absent : ¬ Source dag.val.val r := fun markSource => source
      ((graph_in_degree_zero_iff_source vertices dag.val.val r).mpr markSource)
    have weights : (fun shoot : CoverPredicate (Source dag.val.val) =>
        observe (graphInDegree vertices dag.val.val r + (if shoot.val r then 1 else 0), graphMonopolyCount vertices dag.val.val r)) =
        (fun shoot => if shoot.val r then observe (graphInDegree vertices dag.val.val r + 1, graphMonopolyCount vertices dag.val.val r)
          else observe (graphInDegree vertices dag.val.val r, graphMonopolyCount vertices dag.val.val r)) := by
      funext shoot
      by_cases selected : shoot.val r <;> simp only [selected, ite_true, ite_false, Nat.add_zero]
    rw [weights, flat_marked_cover_portal_weighted_sum vertices (Source dag.val.val) r absent]
    rw [Int.add_comm]

theorem flat_marked_return_core_graph_weighted_count {V : Type u} (vertices : FiniteListing V) (r : V)
    (c : Nat) (size : vertices.elements.length = c - 1) (observe : Nat × Nat → Int) :
    ((flatMarkedReturnCoreGraphListing vertices r).elements.map (fun graph =>
      observe (flatMarkedReturnCoreGraphKey vertices r graph))).sum =
      ((markedSinkDAGListing vertices r).elements.map (fun dag => standaloneValidHeaderFMMReturnCoreWeight c
        (selectionSize vertices.elements (Source dag.val.val), selectionSize vertices.elements (Sink dag.val.val),
          graphInDegree vertices dag.val.val r, graphMonopolyCount vertices dag.val.val r) observe)).sum := by
  let labels : LabelIso (FlatMarkedReturnCoreCode V r) (FlatMarkedReturnCoreGraph V r) :=
    ⟨flatMarkedReturnCoreCodeToGraph vertices r, flatMarkedReturnCoreGraphToCode vertices r,
      flat_marked_return_core_code_graph_code vertices r, flat_marked_return_core_graph_code_graph vertices r⟩
  have moved := weighted_sum_relabel_integer (flatMarkedReturnCoreCodeListing vertices r)
    (flatMarkedReturnCoreGraphListing vertices r) labels
    (fun code => observe (flatMarkedReturnCoreCodeKey vertices r code))
    (fun graph => observe (flatMarkedReturnCoreGraphKey vertices r graph))
    (fun code => congrArg observe (flat_marked_return_core_physical_key vertices r code).symm)
  exact moved.symm.trans (flat_marked_return_core_code_weighted_count vertices r c size observe)

theorem flat_marked_return_core_FSP1_WHOLE_original_items {Other V : Type}
    (vertices : FiniteListing V) (r : V) (c : Nat) (size : vertices.elements.length = c - 1)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (valid : StandaloneValidHeaderFMMSharedM3Models cache)
    (observe : Nat × Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMReturnCoreQuery c cache).1 observe =
      ((flatMarkedReturnCoreGraphListing vertices r).elements.map (fun graph =>
        observe (flatMarkedReturnCoreGraphKey vertices r graph))).sum :=
  (standalone_valid_header_fmm_return_core_query_original_dag_weight c vertices r size cache valid observe).trans
    (flat_marked_return_core_graph_weighted_count vertices r c size observe).symm

noncomputable def flatMarkedReturnCoreCount {V : Type u} (vertices : FiniteListing V) (r : V) (key : Nat × Nat) : Nat :=
  finiteCardinality ⟨subtypeListing (flatMarkedReturnCoreGraphListing vertices r)
    (fun graph => flatMarkedReturnCoreGraphKey vertices r graph = key)⟩

theorem flat_marked_return_core_FSP1_WHOLE_original_lookup {Other V : Type}
    (vertices : FiniteListing V) (r : V) (c : Nat) (size : vertices.elements.length = c - 1)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (valid : StandaloneValidHeaderFMMSharedM3Models cache)
    (key : Nat × Nat) :
    weightedTableLookup (standaloneValidHeaderFMMReturnCoreQuery c cache).1 key =
      (flatMarkedReturnCoreCount vertices r key : Int) := by
  unfold weightedTableLookup
  rw [flat_marked_return_core_FSP1_WHOLE_original_items vertices r c size cache valid]
  exact finite_listing_indicator_count_integer (flatMarkedReturnCoreGraphListing vertices r)
    (fun graph => flatMarkedReturnCoreGraphKey vertices r graph = key)

public theorem fmm_return_core_add_unique (key : Nat × Nat) (weight : Int)
    (table : StandaloneEverywhereDAGTable) (unique : (table.map Prod.fst).Nodup) :
    ((standaloneValidHeaderFMMReturnCoreAdd key weight table).map Prod.fst).Nodup := by
  unfold standaloneValidHeaderFMMReturnCoreAdd
  by_cases zero : weight = 0
  · rw [ite_eq_left zero]; exact unique
  · rw [ite_eq_right zero]
    exact standalone_everywhere_dag_insert_unique (key, weight) table unique

public theorem fmm_return_core_item_unique (c : Nat) (entry : StandaloneValidHeaderFMMMarkedKey × Int)
    (table : StandaloneEverywhereDAGTable) (unique : (table.map Prod.fst).Nodup) :
    ((standaloneValidHeaderFMMReturnCoreItem c table entry).map Prod.fst).Nodup := by
  unfold standaloneValidHeaderFMMReturnCoreItem
  dsimp only
  by_cases source : entry.1.2.2.1 = 0
  · rw [ite_eq_left source]
    exact fmm_return_core_add_unique _ _ table unique
  · rw [ite_eq_right source]
    simp only [List.foldl_cons, List.foldl_nil]
    exact fmm_return_core_add_unique _ _ _ (fmm_return_core_add_unique _ _ table unique)

theorem flat_marked_return_core_FSP1_rows_unique (c : Nat) (child : StandaloneValidHeaderFMMMarkedTable)
    (table : StandaloneEverywhereDAGTable) (unique : (table.map Prod.fst).Nodup) :
    ((standaloneValidHeaderFMMReturnCoreRows c child table).map Prod.fst).Nodup := by
  induction child generalizing table with
  | nil => exact unique
  | cons entry rest ih =>
    change ((standaloneValidHeaderFMMReturnCoreRows c rest
      (standaloneValidHeaderFMMReturnCoreItem c table entry)).map Prod.fst).Nodup
    exact ih _ (fmm_return_core_item_unique c entry table unique)

theorem flat_marked_return_core_FSP1_WHOLE_original_dictionary {Other V : Type}
    (vertices : FiniteListing V) (r : V) (c : Nat) (size : vertices.elements.length = c - 1)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (valid : StandaloneValidHeaderFMMSharedM3Models cache)
    (key : Nat × Nat) :
    ((standaloneValidHeaderFMMReturnCoreQuery c cache).1.lookup key).getD 0 =
      (flatMarkedReturnCoreCount vertices r key : Int) := by
  have unique : ((standaloneValidHeaderFMMReturnCoreQuery c cache).1.map Prod.fst).Nodup :=
    flat_marked_return_core_FSP1_rows_unique c _ [] List.nodup_nil
  rw [← standalone_everywhere_dag_dictionary_lookup _ unique key]
  exact flat_marked_return_core_FSP1_WHOLE_original_lookup vertices r c size cache valid key

end ReducibleFlow.Formal

