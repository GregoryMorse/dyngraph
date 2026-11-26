module
public import FlatMarkedFullReturnCoreInverses

@[expose] public section

/-! The WHOLE literal return clause derives unique completed-core membership.
Terminal old-sink membership is proved from actual return arcs, not supplied
as a grammar assumption. -/
namespace ReducibleFlow.Formal
universe u

theorem flat_marked_canonical_terminal_payload_literal_return_old_sink_iff
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (payload : (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).Terminal) :
    ((∀ b, flatMarkedTerminalGraphObserver kg c vertices h allocation (fun _ => False) payload
      ((flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).physical (labels.forward (some r))) b → b = h) ↔
      Sink (graphOldRelation (flatMarkedTransportFlatStrong labels.symm (label_iso_backward_root labels roots)
        ((flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).graphs.forward payload))) r) := by
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
  let decoded := frame.graphs.forward payload
  let graph := flatMarkedTransportFlatStrong labels.symm (label_iso_backward_root labels roots) decoded
  have conditions := (flat_marked_actual_terminal_core_predicates_BOTH_iff kg c vertices h allocation
    (fun _ => False) payload (labels.forward (some r))).1
  constructor
  · intro physical b edge
    have onlyLeaf := conditions.mp physical
    change decoded.val (labels.forward (some r)) (labels.forward (some b)) at edge
    have atEntry := onlyLeaf (labels.forward (some b)) edge
    have atRoot := label_iso_injective labels (atEntry.trans roots.symm)
    cases atRoot
  · intro sink
    apply conditions.mpr
    intro b edge
    have old : graph.val (some r) (labels.backward b) := by
      change decoded.val (labels.forward (some r)) (labels.forward (labels.backward b))
      rw [labels.right_inverse]
      exact edge
    have atRoot := ((flat_marked_full_return_core_literal_return_clause interiors r graph).mp sink (labels.backward b)).mp old
    exact (labels.right_inverse b).symm.trans ((congrArg labels.forward atRoot).trans roots)

theorem flat_marked_canonical_WHOLE_literal_return_unique_full_core_fiber_iff
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code) :
    let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
    ((∀ b, ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val
      (frame.physical (labels.forward (some r))) b → b = h) ↔
      ∃ core : FlatMarkedFullReturnCoreCode Other r,
        (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code =
          flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r core.1 core.2 ∧
        (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun v => v = frame.physical (labels.forward (some r)))).avoids code ∧
        ∀ other : FlatMarkedFullReturnCoreCode Other r,
          (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code =
            flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r other.1 other.2 → other = core) := by
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
  let ret := frame.physical (labels.forward (some r))
  let payload := (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code
  have terminal := flat_marked_actual_terminal_core_physical_labels kg c vertices h allocation (fun _ => False) (labels.forward (some r))
  have whole := flat_marked_recursive_return_clause_BOTH_iff kg c vertices h allocation ret terminal code
  have actual := (flat_marked_terminal_predicates_actual_getter_BOTH_iff kg c vertices h allocation
    (fun _ => False) ret terminal code).1
  constructor
  · intro returnClause
    have clauses := whole.mp returnClause
    have physical := actual.mp clauses.1
    have sink := (flat_marked_canonical_terminal_payload_literal_return_old_sink_iff kg c vertices h allocation
      interiors labels roots r payload).mp physical
    obtain ⟨core, recovered, unique⟩ := flat_marked_actual_terminal_payload_FULL_core_exhaustive_unique kg c vertices h allocation
      interiors labels roots r payload sink
    exact ⟨core, recovered.symm, clauses.2, fun other same => unique other same.symm⟩
  · rintro ⟨core, getter, rows, _⟩
    apply whole.mpr
    refine ⟨actual.mpr ?_, rows⟩
    rw [getter]
    exact (flat_marked_actual_completed_terminal_payload_return_bits_FULL_q kg c vertices h allocation
      (fun _ => False) interiors labels roots r core.1 core.2).1

end ReducibleFlow.Formal

