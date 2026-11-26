module
public import TerminalWeightedPorts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {B : Type u} {C : Type w}

noncomputable def terminalPredecessor (vertices : FiniteListing V) {a b : V}
    (graph : TwoRootTerminalGraph V a b) : V :=
  Classical.choose (two_root_terminal_mark_predecessors vertices graph.property).1

theorem terminal_predecessor_edge (vertices : FiniteListing V) {a b : V}
    (graph : TwoRootTerminalGraph V a b) : graph.val (terminalPredecessor vertices graph) a :=
  (Classical.choose_spec (two_root_terminal_mark_predecessors vertices graph.property).1).1

theorem terminal_predecessor_only (vertices : FiniteListing V) {a b : V}
    (graph : TwoRootTerminalGraph V a b) {p : V} (edge : graph.val p a) :
    p = terminalPredecessor vertices graph :=
  (Classical.choose_spec (two_root_terminal_mark_predecessors vertices graph.property).1).2 p edge

theorem terminal_predecessor_away (vertices : FiniteListing V) {a b : V}
    (graph : TwoRootTerminalGraph V a b) : terminalPredecessor vertices graph ≠ a := by
  intro same
  exact graph.property.loopless a
    (Eq.mp (congrArg (fun p => graph.val p a) same) (terminal_predecessor_edge vertices graph))

noncomputable def terminalPredecessorMass (vertices : FiniteListing V) (weight : V → Nat)
    (a b p : V) : Nat := by
  classical
  exact ((twoRootTerminalGraphListing vertices a b).elements.map (fun graph =>
    if terminalPredecessor vertices graph = p then graphMassWeight vertices weight graph.val else 0)).sum

/-- Summing the distribution over actual predecessor labels recovers
the actual weighted terminal family. Unique predecessors prevent double counting. -/
theorem terminal_predecessor_mass_total (vertices : FiniteListing V) (weight : V → Nat) (a b : V) :
    (vertices.elements.map (terminalPredecessorMass vertices weight a b)).sum =
      ((twoRootTerminalGraphListing vertices a b).elements.map
        (fun graph => graphMassWeight vertices weight graph.val)).sum := by
  classical
  unfold terminalPredecessorMass
  rw [sum_map_exchange]
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  have terms : (vertices.elements.map (fun p =>
      if terminalPredecessor vertices graph = p then graphMassWeight vertices weight graph.val else 0)) =
      vertices.elements.map (fun p =>
        if p = terminalPredecessor vertices graph then graphMassWeight vertices weight graph.val else 0) := by
    apply List.map_congr_left
    intro p _
    by_cases same : p = terminalPredecessor vertices graph
    · simp only [same]
    · simp only [if_neg same, if_neg (Ne.symm same)]
  rw [terms]
  exact sum_map_single_weight vertices.nodup _ (vertices.complete _) _

theorem terminal_port_first_predecessor_edge {I : B → B → Prop} {F : Option C → Option C → Prop}
    {entry exit : B} {a : C} {p : Option C} (edge : F p (some a)) :
    terminalPortRelation I F entry exit (terminalSourcePort exit p) (.inr a) := by
  cases p with
  | none => exact ⟨rfl, edge⟩
  | some p => exact edge

theorem terminal_port_first_predecessor_only {I : B → B → Prop} {F : Option C → Option C → Prop}
    {entry exit : B} {a : C} {p : Option C} (only : ∀ q, F q (some a) → q = p)
    {v : Sum B C} (edge : terminalPortRelation I F entry exit v (.inr a)) :
    v = terminalSourcePort exit p := by
  cases v with
  | inl v =>
    have same := only none edge.2
    rw [← same]
    exact congrArg Sum.inl edge.1
  | inr v =>
    have same := only (some v) edge
    exact congrArg (terminalSourcePort exit) same

/-- The first mark's predecessor is the chosen inner exit precisely
when the exterior predecessor is its block atom; otherwise it is an exterior label. -/
theorem terminal_port_production_predecessor (innerVertices : FiniteListing B)
    (outerVertices : FiniteListing C) (a : C) (b : B) (data : TerminalPortProduction B C a b) :
    terminalPredecessor (sumListing innerVertices outerVertices)
      ⟨(terminalPortProductionGraph innerVertices outerVertices a b data).val,
        (terminalPortProductionGraph innerVertices outerVertices a b data).property.1⟩ =
      terminalSourcePort data.snd.snd.1.val
        (terminalPredecessor (optionVertexListing outerVertices)
          ⟨data.snd.snd.2.val, data.snd.snd.2.property.1⟩) := by
  apply terminal_port_first_predecessor_only
    (fun q edge => terminal_predecessor_only (optionVertexListing outerVertices)
      ⟨data.snd.snd.2.val, data.snd.snd.2.property.1⟩ edge)
  exact terminal_predecessor_edge (sumListing innerVertices outerVertices)
    ⟨(terminalPortProductionGraph innerVertices outerVertices a b data).val,
      (terminalPortProductionGraph innerVertices outerVertices a b data).property.1⟩

/-- Evaluating all exits and all outer orders leaves a weighted sum
over smaller terminal graphs, retaining each graph's true predecessor. -/
theorem terminal_fixed_block_mass_evaluated (innerVertices : FiniteListing B) (outerVertices : FiniteListing C)
    (innerWeight : B → Nat) (outerWeight : C → Nat) (a : C) (b : B) :
    ((fixedBlockTerminalGraphListing innerVertices outerVertices a b).elements.map (fun graph =>
      graphMassWeight (sumListing innerVertices outerVertices) (Sum.elim innerWeight outerWeight) graph.val)).sum =
      Factorial (outerVertices.elements.length - 1) * terminalExteriorMass outerVertices outerWeight a *
        (innerVertices.elements.map (fun entry =>
          ((twoRootTerminalGraphListing innerVertices entry b).elements.map (fun inner =>
            graphMassWeight innerVertices innerWeight inner.val *
              (innerWeight entry + innerWeight (terminalPredecessor innerVertices inner)))).sum)).sum := by
  rw [terminal_fixed_block_production_mass]
  unfold terminalPortProductionListing
  rw [weighted_sigma_sum]
  have rows : ∀ entry, ((sigmaListing (twoRootTerminalGraphListing innerVertices entry b)
      (fun inner => productListing (allowedTerminalExitListing innerVertices inner.val entry)
        (flatTerminalGraphListing (optionVertexListing outerVertices) (some a) none))).elements.map
      (fun data => graphMassWeight innerVertices innerWeight data.fst.val *
        graphMassWeight (optionVertexListing outerVertices)
          (protectedMass (innerWeight data.snd.1.val) outerWeight) data.snd.2.val)).sum =
      Factorial (outerVertices.elements.length - 1) * terminalExteriorMass outerVertices outerWeight a *
        ((twoRootTerminalGraphListing innerVertices entry b).elements.map (fun inner =>
          graphMassWeight innerVertices innerWeight inner.val *
            (innerWeight entry + innerWeight (terminalPredecessor innerVertices inner)))).sum := by
    intro entry
    rw [weighted_sigma_sum]
    have each : ∀ inner : TwoRootTerminalGraph B entry b,
        ((productListing (allowedTerminalExitListing innerVertices inner.val entry)
          (flatTerminalGraphListing (optionVertexListing outerVertices) (some a) none)).elements.map
          (fun data => graphMassWeight innerVertices innerWeight inner.val *
            graphMassWeight (optionVertexListing outerVertices)
              (protectedMass (innerWeight data.1.val) outerWeight) data.2.val)).sum =
        (Factorial (outerVertices.elements.length - 1) * terminalExteriorMass outerVertices outerWeight a) *
          (graphMassWeight innerVertices innerWeight inner.val *
            (innerWeight entry + innerWeight (terminalPredecessor innerVertices inner))) := by
      intro inner
      rw [sum_map_mul_left_nat, terminal_port_exit_outer_mass_sum innerVertices outerVertices innerWeight outerWeight a
        inner (terminal_predecessor_edge innerVertices inner)
        (fun _ edge => terminal_predecessor_only innerVertices inner edge)]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [congrArg List.sum (List.map_congr_left (fun inner _ => each inner)), sum_map_mul_left_nat]
  rw [congrArg List.sum (List.map_congr_left (fun entry _ => rows entry)), sum_map_mul_left_nat]

end ReducibleFlow.Formal

