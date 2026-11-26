module
public import StandaloneValidHeaderFMMReturnCoreRows

@[expose] public section

/-! Literal FSP1core graph/code inverses on physical labels: designated
interior sink returns only to the entry; only-R entry-return bits are
omitted here and restored by the later Is/M completion. -/
namespace ReducibleFlow.Formal

universe u
open Classical

def FlatMarkedDeferredReturnPredicate {V : Type u} (E : V → V → Prop) (r : V) :=
  {bits : CoverPredicate (Sink E) // ∀ a, OnlyOutputNeighbor E r a → ¬ bits.val a}

abbrev FlatMarkedReturnCoreCode (V : Type u) (r : V) :=
  (dag : MarkedSinkDAG V r) × (CoverPredicate (Source dag.val.val) ×
    FlatMarkedDeferredReturnPredicate dag.val.val r)

def FlatMarkedReturnCoreGraph (V : Type u) (r : V) :=
  {graph : FlatStrongGraph (Option V) none //
    (∀ b, graph.val (some r) b ↔ b = none) ∧
    ∀ a, OnlyOutputNeighbor (graphOldRelation graph) r a → ¬ graph.val (some a) none}

noncomputable def flatMarkedReturnCoreCodeToGraph {V : Type u} (vertices : FiniteListing V) (r : V)
    (code : FlatMarkedReturnCoreCode V r) : FlatMarkedReturnCoreGraph V r := by
  let data : FlatStrongData V := ⟨code.1.val, code.2.1, code.2.2.val⟩
  let graph := flatStrongDataToGraph vertices data
  refine ⟨graph, ?_, ?_⟩
  · intro b
    cases b with
    | none =>
      constructor
      · intro _; rfl
      · intro _
        exact code.2.2.val.property r code.1.property
    | some b =>
      constructor
      · intro edge
        exact False.elim (code.1.property b edge)
      · intro equal; cases equal
  · intro a only
    exact code.2.2.property a only

noncomputable def flatMarkedReturnCoreGraphToCode {V : Type u} (vertices : FiniteListing V) (r : V)
    (graph : FlatMarkedReturnCoreGraph V r) : FlatMarkedReturnCoreCode V r := by
  let data := flatStrongGraphToData vertices graph.val
  have sink : Sink data.1.val r := by
    intro a edge
    have impossible := (graph.property.1 (some a)).mp edge
    cases impossible
  exact ⟨⟨data.1, sink⟩, data.2.1, ⟨data.2.2, graph.property.2⟩⟩

theorem flat_marked_return_core_graph_code_graph {V : Type u} (vertices : FiniteListing V) (r : V)
    (graph : FlatMarkedReturnCoreGraph V r) :
    flatMarkedReturnCoreCodeToGraph vertices r (flatMarkedReturnCoreGraphToCode vertices r graph) = graph := by
  apply Subtype.ext
  change flatStrongDataToGraph vertices (flatStrongGraphToData vertices graph.val) = graph.val
  exact flat_strong_graph_data_graph vertices graph.val

theorem flat_marked_return_core_code_graph_code {V : Type u} (vertices : FiniteListing V) (r : V)
    (code : FlatMarkedReturnCoreCode V r) :
    flatMarkedReturnCoreGraphToCode vertices r (flatMarkedReturnCoreCodeToGraph vertices r code) = code := by
  rcases code with ⟨⟨⟨E, acyclic⟩, sink⟩, ⟨shoot, shootCovered⟩, ⟨⟨drain, drainCovered⟩, omitted⟩⟩
  rfl

noncomputable def flatMarkedDeferredReturnListing {V : Type u} (vertices : FiniteListing V)
    (E : V → V → Prop) (r : V) : FiniteListing (FlatMarkedDeferredReturnPredicate E r) :=
  subtypeListing (coverPredicateListing vertices (Sink E)) _

noncomputable def flatMarkedReturnCoreCodeListing {V : Type u} (vertices : FiniteListing V) (r : V) :
    FiniteListing (FlatMarkedReturnCoreCode V r) :=
  sigmaListing (markedSinkDAGListing vertices r) (fun dag => productListing
    (coverPredicateListing vertices (Source dag.val.val)) (flatMarkedDeferredReturnListing vertices dag.val.val r))

noncomputable def flatMarkedReturnCoreGraphListing {V : Type u} (vertices : FiniteListing V) (r : V) :
    FiniteListing (FlatMarkedReturnCoreGraph V r) :=
  subtypeListing (flatStrongGraphListing (optionVertexListing vertices) none) _

theorem flat_marked_return_core_WHOLE_graph_code_count {V : Type u} (vertices : FiniteListing V) (r : V) :
    finiteCardinality ⟨flatMarkedReturnCoreGraphListing vertices r⟩ =
      finiteCardinality ⟨flatMarkedReturnCoreCodeListing vertices r⟩ :=
  cardinality_bijection _ _ (flatMarkedReturnCoreGraphToCode vertices r) (flatMarkedReturnCoreCodeToGraph vertices r)
    (flat_marked_return_core_graph_code_graph vertices r) (flat_marked_return_core_code_graph_code vertices r)

theorem flat_marked_return_core_physical_full_indegree {V : Type u} (vertices : FiniteListing V) (r : V)
    (code : FlatMarkedReturnCoreCode V r) :
    graphInDegree (optionListing vertices) (flatMarkedReturnCoreCodeToGraph vertices r code).val.val (some r) =
      (if code.2.1.val r then 1 else 0) + graphInDegree vertices code.1.val.val r := by
  unfold graphInDegree
  rw [selection_size_option_split]
  rfl

end ReducibleFlow.Formal

