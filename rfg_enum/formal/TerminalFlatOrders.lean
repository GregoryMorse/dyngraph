module
public import TerminalWeightedRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

theorem terminal_predecessor_graph_iso (source : FiniteListing V) (target : FiniteListing W)
    {a b : V} {c d : W} (left : TwoRootTerminalGraph V a b) (right : TwoRootTerminalGraph W c d)
    (iso : GraphIso left.val right.val) (first : iso.forward a = c) :
    iso.forward (terminalPredecessor source left) = terminalPredecessor target right := by
  apply terminal_predecessor_only target right
  have edge := (iso.edge_iff _ _).mp (terminal_predecessor_edge source left)
  rw [first] at edge
  exact edge

theorem ordered_fan_predecessor (vertices : FiniteListing V) (b : V) (order : RootedCycleOrder vertices b) :
    terminalPredecessor (optionVertexListing vertices)
      ⟨(orderedFanGraph vertices b order).val, (orderedFanGraph vertices b order).property.1⟩ =
      some (orderedFanEnd vertices b order) := by
  exact (terminal_predecessor_only (optionVertexListing vertices)
    ⟨(orderedFanGraph vertices b order).val, (orderedFanGraph vertices b order).property.1⟩
    (show (orderedFanGraph vertices b order).val (some (orderedFanEnd vertices b order)) none from rfl)).symm

noncomputable def orderedFlatTerminalGraph (vertices : FiniteListing V) {a b : V} (away : b ≠ a)
    (order : RootedCycleOrder (subtypeListing vertices (fun v => v ≠ a)) ⟨b, away⟩) :
    FlatTerminalGraph V a b :=
  flatTerminalBackward vertices away
    (orderedFanGraph (subtypeListing vertices (fun v => v ≠ a)) ⟨b, away⟩ order)

theorem ordered_flat_terminal_predecessor (vertices : FiniteListing V) {a b : V} (away : b ≠ a)
    (order : RootedCycleOrder (subtypeListing vertices (fun v => v ≠ a)) ⟨b, away⟩) :
    terminalPredecessor vertices
      ⟨(orderedFlatTerminalGraph vertices away order).val, (orderedFlatTerminalGraph vertices away order).property.1⟩ =
      (orderedFanEnd (subtypeListing vertices (fun v => v ≠ a)) ⟨b, away⟩ order).val := by
  let old := subtypeListing vertices (fun v => v ≠ a)
  let fan := orderedFanGraph old ⟨b, away⟩ order
  have transported := terminal_predecessor_graph_iso (optionVertexListing old) vertices
    ⟨fan.val, fan.property.1⟩
    ⟨(orderedFlatTerminalGraph vertices away order).val, (orderedFlatTerminalGraph vertices away order).property.1⟩
    (transportedRelationIso (splitRootLabels a).symm fan.val) rfl
  rw [ordered_fan_predecessor] at transported
  exact transported.symm

noncomputable def flatTerminalOrder (vertices : FiniteListing V) {a b : V} (away : b ≠ a)
    (graph : FlatTerminalGraph V a b) :
    RootedCycleOrder (subtypeListing vertices (fun v => v ≠ a)) ⟨b, away⟩ :=
  Classical.choose (ordered_fan_graph_surjective (subtypeListing vertices (fun v => v ≠ a))
    ⟨b, away⟩ (flatTerminalForward vertices away graph))

theorem flat_terminal_order_graph (vertices : FiniteListing V) {a b : V} (away : b ≠ a)
    (graph : FlatTerminalGraph V a b) :
    orderedFlatTerminalGraph vertices away (flatTerminalOrder vertices away graph) = graph := by
  have constructed := Classical.choose_spec
    (ordered_fan_graph_surjective (subtypeListing vertices (fun v => v ≠ a))
      ⟨b, away⟩ (flatTerminalForward vertices away graph))
  exact (congrArg (flatTerminalBackward vertices away) constructed).trans
    (flat_terminal_graph_roundtrip vertices away graph)

theorem flat_terminal_graph_order (vertices : FiniteListing V) {a b : V} (away : b ≠ a)
    (order : RootedCycleOrder (subtypeListing vertices (fun v => v ≠ a)) ⟨b, away⟩) :
    flatTerminalOrder vertices away (orderedFlatTerminalGraph vertices away order) = order := by
  apply ordered_fan_graph_injective (subtypeListing vertices (fun v => v ≠ a)) ⟨b, away⟩
  have constructed := Classical.choose_spec
    (ordered_fan_graph_surjective (subtypeListing vertices (fun v => v ≠ a))
      ⟨b, away⟩ (flatTerminalForward vertices away (orderedFlatTerminalGraph vertices away order)))
  exact constructed.trans (flat_terminal_hub_roundtrip vertices away _)

noncomputable def flatTerminalOrderLabels (vertices : FiniteListing V) {a b : V} (away : b ≠ a) :
    LabelIso (FlatTerminalGraph V a b)
      (RootedCycleOrder (subtypeListing vertices (fun v => v ≠ a)) ⟨b, away⟩) :=
  ⟨flatTerminalOrder vertices away, orderedFlatTerminalGraph vertices away,
    flat_terminal_order_graph vertices away, flat_terminal_graph_order vertices away⟩

/-- Every predecessor-sensitive flat weight is a sum over ordinary
Hamiltonian orders. The tracked predecessor is their actual last label. -/
theorem flat_terminal_observed_mass (vertices : FiniteListing V) (weight : V → Nat) {a b : V}
    (away : b ≠ a) (observe : V → Nat) :
    ((flatTerminalGraphListing vertices a b).elements.map (fun graph =>
      graphMassWeight vertices weight graph.val * observe (terminalPredecessor vertices ⟨graph.val, graph.property.1⟩))).sum =
      (weight a ^ (vertices.elements.length - 1) *
        ((subtypeListing vertices (fun v => v ≠ a)).elements.map (fun v => weight v.val)).prod) *
        ((rootedCycleOrderListing (subtypeListing vertices (fun v => v ≠ a)) ⟨b, away⟩).elements.map
          (fun order => observe (orderedFanEnd (subtypeListing vertices (fun v => v ≠ a)) ⟨b, away⟩ order).val)).sum := by
  have transported := weighted_sum_relabel (flatTerminalGraphListing vertices a b)
    (rootedCycleOrderListing (subtypeListing vertices (fun v => v ≠ a)) ⟨b, away⟩)
    (flatTerminalOrderLabels vertices away)
    (fun graph => graphMassWeight vertices weight graph.val *
      observe (terminalPredecessor vertices ⟨graph.val, graph.property.1⟩))
    (fun order => (weight a ^ (vertices.elements.length - 1) *
      ((subtypeListing vertices (fun v => v ≠ a)).elements.map (fun v => weight v.val)).prod) *
      observe (orderedFanEnd (subtypeListing vertices (fun v => v ≠ a)) ⟨b, away⟩ order).val) (by
      intro graph
      have last := ordered_flat_terminal_predecessor vertices away (flatTerminalOrder vertices away graph)
      rw [flat_terminal_order_graph] at last
      rw [flat_terminal_graph_weight, last]
      rfl)
  exact transported.trans (sum_map_mul_left_nat _ _ _)

end ReducibleFlow.Formal

