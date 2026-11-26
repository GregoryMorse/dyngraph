module
public import StandaloneValidHeaderFMMIsCoreRows

@[expose] public section

/-! BOTH inverses for complete terminal return cores. The graph family is
literal FlatStrong with interior DAG sink r; onlyR entry bits are restored,
not imposed as an extra grammar or counted twice. -/
namespace ReducibleFlow.Formal
universe u

abbrev FlatMarkedFullReturnCoreCode (V : Type u) (r : V) :=
  (core : FlatMarkedReturnCoreCode V r) × FlatMarkedOnlyRBits core.1.val.val r

def FlatMarkedFullReturnCoreGraph (V : Type u) (r : V) :=
  {graph : FlatStrongGraph (Option V) none // Sink (graphOldRelation graph) r}

public abbrev FlatMarkedSinkStrongData (V : Type u) (r : V) :=
  {data : FlatStrongData V // Sink data.1.val r}

public def flatMarkedFullCoreToData {V : Type u} (r : V) (code : FlatMarkedFullReturnCoreCode V r) :
    FlatMarkedSinkStrongData V r :=
  ⟨⟨code.1.1.val, code.1.2.1, flatMarkedJoinReturnCover code.1.1.val.val r (code.1.2.2, code.2)⟩, code.1.1.property⟩

public def flatMarkedFullDataToCore {V : Type u} (r : V) (data : FlatMarkedSinkStrongData V r) :
    FlatMarkedFullReturnCoreCode V r :=
  let split := flatMarkedSplitReturnCover data.val.1.val r data.val.2.2
  ⟨⟨⟨data.val.1, data.property⟩, data.val.2.1, split.1⟩, split.2⟩

public theorem flatMarkedFullDataCoreData {V : Type u} (r : V) (data : FlatMarkedSinkStrongData V r) :
    flatMarkedFullCoreToData r (flatMarkedFullDataToCore r data) = data := by
  apply Subtype.ext
  rcases data with ⟨⟨dag, shoot, returns⟩, sink⟩
  change (⟨dag, shoot, flatMarkedJoinReturnCover dag.val r (flatMarkedSplitReturnCover dag.val r returns)⟩ : FlatStrongData V) =
    ⟨dag, shoot, returns⟩
  rw [flat_marked_join_split_return_cover]

public theorem flatMarkedFullCoreDataCore {V : Type u} (r : V) (code : FlatMarkedFullReturnCoreCode V r) :
    flatMarkedFullDataToCore r (flatMarkedFullCoreToData r code) = code := by
  rcases code with ⟨⟨dag, shoot, returns⟩, bits⟩
  let build : FlatMarkedDeferredReturnPredicate dag.val.val r × FlatMarkedOnlyRBits dag.val.val r →
      FlatMarkedFullReturnCoreCode V r := fun data => ⟨⟨dag, shoot, data.1⟩, data.2⟩
  exact congrArg build (flat_marked_split_join_return_cover dag.val.val r (returns, bits))

public noncomputable def flatMarkedFullDataToGraph {V : Type u} (vertices : FiniteListing V) (r : V)
    (data : FlatMarkedSinkStrongData V r) : FlatMarkedFullReturnCoreGraph V r :=
  ⟨flatStrongDataToGraph vertices data.val, data.property⟩

public noncomputable def flatMarkedFullGraphToData {V : Type u} (vertices : FiniteListing V) (r : V)
    (graph : FlatMarkedFullReturnCoreGraph V r) : FlatMarkedSinkStrongData V r :=
  ⟨flatStrongGraphToData vertices graph.val, graph.property⟩

noncomputable def flatMarkedFullReturnCoreCodeToGraph {V : Type u} (vertices : FiniteListing V) (r : V)
    (code : FlatMarkedFullReturnCoreCode V r) : FlatMarkedFullReturnCoreGraph V r :=
  flatMarkedFullDataToGraph vertices r (flatMarkedFullCoreToData r code)

noncomputable def flatMarkedFullReturnCoreGraphToCode {V : Type u} (vertices : FiniteListing V) (r : V)
    (graph : FlatMarkedFullReturnCoreGraph V r) : FlatMarkedFullReturnCoreCode V r :=
  flatMarkedFullDataToCore r (flatMarkedFullGraphToData vertices r graph)

theorem flat_marked_full_return_core_graph_code_graph {V : Type u} (vertices : FiniteListing V) (r : V)
    (graph : FlatMarkedFullReturnCoreGraph V r) :
    flatMarkedFullReturnCoreCodeToGraph vertices r (flatMarkedFullReturnCoreGraphToCode vertices r graph) = graph := by
  have data := flatMarkedFullDataCoreData r (flatMarkedFullGraphToData vertices r graph)
  have moved := congrArg (flatMarkedFullDataToGraph vertices r) data
  exact moved.trans (Subtype.ext (flat_strong_graph_data_graph vertices graph.val))

theorem flat_marked_full_return_core_code_graph_code {V : Type u} (vertices : FiniteListing V) (r : V)
    (code : FlatMarkedFullReturnCoreCode V r) :
    flatMarkedFullReturnCoreGraphToCode vertices r (flatMarkedFullReturnCoreCodeToGraph vertices r code) = code := by
  have data : flatMarkedFullGraphToData vertices r (flatMarkedFullDataToGraph vertices r (flatMarkedFullCoreToData r code)) =
      flatMarkedFullCoreToData r code := Subtype.ext (flat_strong_data_graph_data vertices (flatMarkedFullCoreToData r code).val)
  exact (congrArg (flatMarkedFullDataToCore r) data).trans (flatMarkedFullCoreDataCore r code)

theorem flat_marked_full_return_core_graph_is_actual_completion {V : Type u} (vertices : FiniteListing V) (r : V)
    (code : FlatMarkedFullReturnCoreCode V r) :
    (flatMarkedFullReturnCoreCodeToGraph vertices r code).val = flatMarkedCompletedReturnCoreGraph vertices r code.1 code.2 := rfl

noncomputable def flatMarkedFullReturnCoreCodeListing {V : Type u} (vertices : FiniteListing V) (r : V) :
    FiniteListing (FlatMarkedFullReturnCoreCode V r) :=
  sigmaListing (flatMarkedReturnCoreCodeListing vertices r)
    (fun core => flatMarkedOnlyRBitsListing vertices core.1.val.val r)

noncomputable def flatMarkedFullReturnCoreGraphListing {V : Type u} (vertices : FiniteListing V) (r : V) :
    FiniteListing (FlatMarkedFullReturnCoreGraph V r) :=
  subtypeListing (flatStrongGraphListing (optionListing vertices) none) (fun graph => Sink (graphOldRelation graph) r)

theorem flat_marked_full_return_core_WHOLE_graph_code_count {V : Type u} (vertices : FiniteListing V) (r : V) :
    finiteCardinality ⟨flatMarkedFullReturnCoreGraphListing vertices r⟩ =
      ((flatMarkedReturnCoreCodeListing vertices r).elements.map (fun core =>
        2 ^ graphMonopolyCount vertices core.1.val.val r)).sum := by
  have all := cardinality_bijection ⟨flatMarkedFullReturnCoreCodeListing vertices r⟩
    ⟨flatMarkedFullReturnCoreGraphListing vertices r⟩ (flatMarkedFullReturnCoreCodeToGraph vertices r)
    (flatMarkedFullReturnCoreGraphToCode vertices r)
    (flat_marked_full_return_core_code_graph_code vertices r) (flat_marked_full_return_core_graph_code_graph vertices r)
  rw [← all, cardinality_sigma (flatMarkedReturnCoreCodeListing vertices r)
    (fun core => ⟨flatMarkedOnlyRBitsListing vertices core.1.val.val r⟩) ⟨flatMarkedFullReturnCoreCodeListing vertices r⟩]
  exact congrArg List.sum (List.map_congr_left (fun core _ => flat_marked_onlyR_bits_count vertices core.1.val.val r))

theorem flat_marked_full_return_core_literal_return_clause {V : Type u} (vertices : FiniteListing V) (r : V)
    (graph : FlatStrongGraph (Option V) none) :
    Sink (graphOldRelation graph) r ↔ ∀ b, graph.val (some r) b ↔ b = none := by
  constructor
  · intro sink b
    cases b with
    | none =>
      exact ⟨fun _ => rfl, fun _ => (flatStrongGraphToData vertices graph).2.2.property r sink⟩
    | some b =>
      exact ⟨fun edge => False.elim (sink b edge), fun same => by cases same⟩
  · intro only b edge
    have impossible := (only (some b)).mp edge
    cases impossible

theorem flat_marked_actual_completed_terminal_payload_FULL_core_unique
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (first second : FlatMarkedFullReturnCoreCode Other r)
    (same : flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r first.1 first.2 =
      flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r second.1 second.2) :
    first = second := by
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
  have decoded := congrArg frame.graphs.forward same
  change frame.graphs.forward (frame.graphs.backward (flatMarkedTransportFlatStrong labels roots
      (flatMarkedCompletedReturnCoreGraph interiors r first.1 first.2))) =
    frame.graphs.forward (frame.graphs.backward (flatMarkedTransportFlatStrong labels roots
      (flatMarkedCompletedReturnCoreGraph interiors r second.1 second.2))) at decoded
  rw [frame.graphs.right_inverse, frame.graphs.right_inverse] at decoded
  have unlabelled := congrArg (fun graph : FlatStrongGraph frame.Carrier frame.entry =>
    transportedRelation labels.symm graph.val) decoded
  change transportedRelation labels.symm (transportedRelation labels (flatMarkedCompletedReturnCoreGraph interiors r first.1 first.2).val) =
    transportedRelation labels.symm (transportedRelation labels (flatMarkedCompletedReturnCoreGraph interiors r second.1 second.2).val) at unlabelled
  rw [transported_relation_roundtrip, transported_relation_roundtrip] at unlabelled
  have graphSame : flatMarkedFullReturnCoreCodeToGraph interiors r first = flatMarkedFullReturnCoreCodeToGraph interiors r second :=
    Subtype.ext (Subtype.ext unlabelled)
  have recovered := congrArg (flatMarkedFullReturnCoreGraphToCode interiors r) graphSame
  rw [flat_marked_full_return_core_code_graph_code, flat_marked_full_return_core_code_graph_code] at recovered
  exact recovered

theorem flat_marked_actual_terminal_getter_full_core_cohorts_disjoint
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code)
    (first second : FlatMarkedFullReturnCoreCode Other r)
    (one : (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code =
      flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r first.1 first.2)
    (two : (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code =
      flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r second.1 second.2) :
    first = second :=
  flat_marked_actual_completed_terminal_payload_FULL_core_unique kg c vertices h allocation interiors labels roots r first second
    (one.symm.trans two)

theorem flat_marked_actual_terminal_payload_FULL_core_exhaustive_unique
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other)
    (payload : (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).Terminal)
    (sink : Sink (graphOldRelation (flatMarkedTransportFlatStrong labels.symm (label_iso_backward_root labels roots)
      ((flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).graphs.forward payload))) r) :
    ∃ code : FlatMarkedFullReturnCoreCode Other r,
      flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r code.1 code.2 = payload ∧
      ∀ other : FlatMarkedFullReturnCoreCode Other r,
        flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r other.1 other.2 = payload → other = code := by
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
  let graph := flatMarkedTransportFlatStrong labels.symm (label_iso_backward_root labels roots) (frame.graphs.forward payload)
  let actual : FlatMarkedFullReturnCoreGraph Other r := ⟨graph, sink⟩
  let code := flatMarkedFullReturnCoreGraphToCode interiors r actual
  have recovered := flat_marked_full_return_core_graph_code_graph interiors r actual
  have completed : flatMarkedCompletedReturnCoreGraph interiors r code.1 code.2 = graph := congrArg Subtype.val recovered
  have roundtrip : flatMarkedTransportFlatStrong labels roots graph = frame.graphs.forward payload :=
    Subtype.ext (transported_relation_roundtrip labels.symm (frame.graphs.forward payload).val)
  have samePayload : flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r code.1 code.2 = payload := by
    apply label_iso_injective frame.graphs
    change frame.graphs.forward (frame.graphs.backward (flatMarkedTransportFlatStrong labels roots
      (flatMarkedCompletedReturnCoreGraph interiors r code.1 code.2))) = frame.graphs.forward payload
    rw [frame.graphs.right_inverse]
    exact (congrArg (flatMarkedTransportFlatStrong labels roots) completed).trans roundtrip
  exact ⟨code, samePayload, fun other same => flat_marked_actual_completed_terminal_payload_FULL_core_unique kg c vertices h allocation
    interiors labels roots r other code (same.trans samePayload.symm)⟩


end ReducibleFlow.Formal

