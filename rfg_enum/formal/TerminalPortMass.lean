module
public import TerminalProductionBijection
public import ProtectedBlockKernel
public import GraphMassWeights

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {B : Type u} {C : Type w}

def terminalPortEdgeSplit {I : B → B → Prop} {F : Option C → Option C → Prop} {entry exit : B} :
    DirectedEdge (terminalPortRelation I F entry exit) → Sum (DirectedEdge I) (DirectedEdge F)
  | ⟨(.inl p, .inl q), edge⟩ => .inl ⟨(p, q), edge⟩
  | ⟨(.inl _p, .inr q), edge⟩ => .inr ⟨(none, some q), edge.2⟩
  | ⟨(.inr p, .inl _q), edge⟩ => .inr ⟨(some p, none), edge.2⟩
  | ⟨(.inr p, .inr q), edge⟩ => .inr ⟨(some p, some q), edge⟩

def terminalPortEdgeMerge {I : B → B → Prop} {F : Option C → Option C → Prop} (entry exit : B)
    (loopless : Loopless F) : Sum (DirectedEdge I) (DirectedEdge F) → DirectedEdge (terminalPortRelation I F entry exit)
  | .inl edge => ⟨(.inl edge.val.1, .inl edge.val.2), edge.property⟩
  | .inr edge => ⟨(terminalSourcePort exit edge.val.1, terminalTargetPort entry edge.val.2),
      terminal_port_external_edge (fun same => loopless edge.val.2 (same ▸ edge.property)) edge.property⟩

theorem terminal_port_edge_merge_split {I : B → B → Prop} {F : Option C → Option C → Prop}
    (entry exit : B) (loopless : Loopless F) (edge : DirectedEdge (terminalPortRelation I F entry exit)) :
    terminalPortEdgeMerge entry exit loopless (terminalPortEdgeSplit edge) = edge := by
  rcases edge with ⟨⟨p, q⟩, edge⟩
  cases p with
  | inl p =>
    cases q with
    | inl q => rfl
    | inr q => exact Subtype.ext (Prod.ext (congrArg Sum.inl edge.1.symm) rfl)
  | inr p =>
    cases q with
    | inl q => exact Subtype.ext (Prod.ext rfl (congrArg Sum.inl edge.1.symm))
    | inr q => rfl

theorem terminal_port_edge_split_merge {I : B → B → Prop} {F : Option C → Option C → Prop}
    (entry exit : B) (loopless : Loopless F) (edge : Sum (DirectedEdge I) (DirectedEdge F)) :
    terminalPortEdgeSplit (terminalPortEdgeMerge entry exit loopless edge) = edge := by
  cases edge with
  | inl edge => rcases edge with ⟨⟨p, q⟩, edge⟩; rfl
  | inr edge =>
    rcases edge with ⟨⟨p, q⟩, edge⟩
    cases p with
    | none =>
      cases q with
      | none => exact False.elim (loopless none edge)
      | some q => rfl
    | some p => cases q <;> rfl

def terminalPortEdgeLabels {I : B → B → Prop} {F : Option C → Option C → Prop}
    (entry exit : B) (loopless : Loopless F) :
    LabelIso (DirectedEdge (terminalPortRelation I F entry exit)) (Sum (DirectedEdge I) (DirectedEdge F)) :=
  ⟨terminalPortEdgeSplit, terminalPortEdgeMerge entry exit loopless,
    terminal_port_edge_merge_split entry exit loopless, terminal_port_edge_split_merge entry exit loopless⟩

/-- Port substitution partitions actual directed edges into independent
inner and outer edges. The block atom's source capacity is the chosen
exit's capacity, not the sum of capacities in the inserted block. -/
theorem terminal_port_mass_product (innerVertices : FiniteListing B) (outerVertices : FiniteListing C)
    (innerWeight : B → Nat) (outerWeight : C → Nat) (I : B → B → Prop) (F : Option C → Option C → Prop)
    (entry exit : B) (loopless : Loopless F) :
    graphMassWeight (sumListing innerVertices outerVertices) (Sum.elim innerWeight outerWeight)
      (terminalPortRelation I F entry exit) =
      graphMassWeight innerVertices innerWeight I *
        graphMassWeight (optionVertexListing outerVertices) (protectedMass (innerWeight exit) outerWeight) F := by
  let targetWeight : Sum (DirectedEdge I) (DirectedEdge F) → Nat := fun edge => match edge with
    | .inl edge => innerWeight edge.val.1
    | .inr edge => protectedMass (innerWeight exit) outerWeight edge.val.1
  have products := weighted_product_relabel
    (edgeListing (sumListing innerVertices outerVertices) (terminalPortRelation I F entry exit))
    (sumListing (edgeListing innerVertices I) (edgeListing (optionVertexListing outerVertices) F))
    (terminalPortEdgeLabels entry exit loopless)
    (fun edge => Sum.elim innerWeight outerWeight edge.val.1) targetWeight (by
      intro edge
      rcases edge with ⟨⟨p, q⟩, edge⟩
      cases p with
      | inl p =>
        cases q with
        | inl q => rfl
        | inr q => exact congrArg innerWeight edge.1
      | inr p => cases q <;> rfl)
  rw [graph_mass_weight_edges, graph_mass_weight_edges, graph_mass_weight_edges]
  refine products.trans ?_
  simp only [sumListing, List.map_append, List.map_map, List.prod_append, Function.comp_def, targetWeight]
  rfl

theorem terminal_port_production_mass (innerVertices : FiniteListing B) (outerVertices : FiniteListing C)
    (innerWeight : B → Nat) (outerWeight : C → Nat) (a : C) (b : B)
    (data : TerminalPortProduction B C a b) :
    graphMassWeight (sumListing innerVertices outerVertices) (Sum.elim innerWeight outerWeight)
      (terminalPortProductionGraph innerVertices outerVertices a b data).val =
      graphMassWeight innerVertices innerWeight data.snd.fst.val *
        graphMassWeight (optionVertexListing outerVertices)
          (protectedMass (innerWeight data.snd.snd.1.val) outerWeight) data.snd.snd.2.val :=
  terminal_port_mass_product innerVertices outerVertices innerWeight outerWeight data.snd.fst.val
    data.snd.snd.2.val data.fst data.snd.snd.1.val data.snd.snd.2.property.1.loopless

noncomputable def terminalWeightedProductionLabels (innerVertices : FiniteListing B)
    (outerVertices : FiniteListing C) (a : C) (b : B) :
    LabelIso (FixedBlockTerminalGraph B C a b) (TerminalPortProduction B C a b) :=
  ⟨terminalPortProductionDecode innerVertices outerVertices a b,
    terminalPortProductionGraph innerVertices outerVertices a b,
    terminal_port_production_graph_roundtrip innerVertices outerVertices a b,
    terminal_port_production_data_roundtrip innerVertices outerVertices a b⟩

/-- Weighted enumeration of every actual fixed-block terminal is
induced by its unique production, with the exact exit-source factor. -/
theorem terminal_fixed_block_production_mass (innerVertices : FiniteListing B) (outerVertices : FiniteListing C)
    (innerWeight : B → Nat) (outerWeight : C → Nat) (a : C) (b : B) :
    ((fixedBlockTerminalGraphListing innerVertices outerVertices a b).elements.map (fun graph =>
      graphMassWeight (sumListing innerVertices outerVertices) (Sum.elim innerWeight outerWeight) graph.val)).sum =
      ((terminalPortProductionListing innerVertices outerVertices a b).elements.map (fun data =>
        graphMassWeight innerVertices innerWeight data.snd.fst.val *
          graphMassWeight (optionVertexListing outerVertices)
            (protectedMass (innerWeight data.snd.snd.1.val) outerWeight) data.snd.snd.2.val)).sum := by
  apply weighted_sum_relabel _ _ (terminalWeightedProductionLabels innerVertices outerVertices a b)
  intro graph
  have weight := terminal_port_production_mass innerVertices outerVertices innerWeight outerWeight a b
    (terminalPortProductionDecode innerVertices outerVertices a b graph)
  rw [terminal_port_production_graph_roundtrip] at weight
  exact weight

end ReducibleFlow.Formal

