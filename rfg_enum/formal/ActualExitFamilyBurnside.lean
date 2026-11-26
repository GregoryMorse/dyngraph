module
public import RootExitGraphBurnsideModel
public import RootedPointedEnumeration

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem transported_relation_fixed_sink (labels : LabelIso V V) (edges : V → V → Prop)
    (sink : V) (fixed : labels.forward sink = sink) (noExit : Sink edges sink) :
    Sink (transportedRelation labels edges) sink := by
  have target := graph_iso_sink (transportedRelationIso labels edges) noExit
  change Sink (transportedRelation labels edges) (labels.forward sink) at target
  rw [fixed] at target
  exact target

theorem transported_relation_fixed_coflow (labels : LabelIso V V) (edges : V → V → Prop)
    (exit : V) (fixed : labels.forward exit = exit) (coflow : ∀ vertex, Reach edges vertex exit) :
    ∀ vertex, Reach (transportedRelation labels edges) vertex exit := by
  intro vertex
  have target := (iso_reach_iff (transportedRelationIso labels edges)).mp (coflow (labels.backward vertex))
  change Reach (transportedRelation labels edges) (labels.forward (labels.backward vertex)) (labels.forward exit) at target
  rw [labels.right_inverse, fixed] at target
  exact target

theorem rooted_exit_family_stable (vertices : FiniteListing V) (root exit : V) :
    RootExitRelabelingStable root exit (RootedExit root exit) := by
  intro labels edges valid
  exact ⟨rooted_reducible_family_stable vertices root ⟨labels.val, labels.property.1⟩ edges valid.1,
    transported_relation_fixed_coflow labels.val edges exit labels.property.2 valid.2⟩

theorem rooted_source_sink_family_stable (vertices : FiniteListing V) (root sink : V) :
    RootExitRelabelingStable root sink (RootedSourceSink root sink) := by
  intro labels edges valid
  exact ⟨rooted_reducible_family_stable vertices root ⟨labels.val, labels.property.1⟩ edges valid.1,
    transported_relation_root_source root ⟨labels.val, labels.property.1⟩ edges valid.2.1,
    transported_relation_fixed_sink labels.val edges sink labels.property.2 valid.2.2.1,
    transported_relation_fixed_coflow labels.val edges sink labels.property.2 valid.2.2.2⟩

theorem root_exit_loopless_family_stable (root exit : V) (family : (V → V → Prop) → Prop)
    (stable : RootExitRelabelingStable root exit family) :
    RootExitRelabelingStable root exit (fun edges => Loopless edges ∧ family edges) :=
  fun labels edges valid => ⟨transported_relation_loopless labels.val edges valid.1, stable labels edges valid.2⟩

theorem actual_rooted_exit_burnside_factorial_average (vertices : FiniteListing V)
    (root exit : V) (away : exit ≠ root) :
    (rootExitGraphFamilyOrbitListing vertices root exit
      (fun edges => Loopless edges ∧ RootedExit root exit edges)).elements.length =
      ((rootExitFixingLabelIsoListing vertices root exit).elements.map (fun labels =>
        (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedExit root exit edges)
          labels.val).elements.length)).sum / Factorial (vertices.elements.length - 2) :=
  root_exit_graph_family_burnside_factorial_average vertices root exit away
    (fun edges => Loopless edges ∧ RootedExit root exit edges)
    (root_exit_loopless_family_stable root exit (RootedExit root exit)
      (rooted_exit_family_stable vertices root exit))

theorem actual_source_sink_burnside_factorial_average (vertices : FiniteListing V)
    (root sink : V) (away : sink ≠ root) :
    (rootExitGraphFamilyOrbitListing vertices root sink
      (fun edges => Loopless edges ∧ RootedSourceSink root sink edges)).elements.length =
      ((rootExitFixingLabelIsoListing vertices root sink).elements.map (fun labels =>
        (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedSourceSink root sink edges)
          labels.val).elements.length)).sum / Factorial (vertices.elements.length - 2) :=
  root_exit_graph_family_burnside_factorial_average vertices root sink away
    (fun edges => Loopless edges ∧ RootedSourceSink root sink edges)
    (root_exit_loopless_family_stable root sink (RootedSourceSink root sink)
      (rooted_source_sink_family_stable vertices root sink))

theorem actual_source_sink_plain_burnside_factorial_average (vertices : FiniteListing V)
    (root sink : V) (away : sink ≠ root) :
    (graphFamilyPlainOrbitListing vertices (fun edges => Loopless edges ∧ RootedSourceSink root sink edges)).elements.length =
      ((rootExitFixingLabelIsoListing vertices root sink).elements.map (fun labels =>
        (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedSourceSink root sink edges)
          labels.val).elements.length)).sum / Factorial (vertices.elements.length - 2) :=
  (canonical_source_sink_plain_root_exit_class_count vertices root sink
    (fun edges => Loopless edges ∧ RootedSourceSink root sink edges)
    (fun _ valid => ⟨valid.2.2.1, valid.2.1.1, valid.2.2.2.1, valid.2.2.2.2⟩)).trans
      (actual_source_sink_burnside_factorial_average vertices root sink away)

end ReducibleFlow.Formal


