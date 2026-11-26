module
public import TerminalDistributionGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {B : Type u} {C : Type w}

abbrev TerminalOuterOrder (vertices : FiniteListing C) (a : C) :=
  RootedCycleOrder (subtypeListing (optionVertexListing vertices) (fun v => v ≠ some a)) ⟨none, by simp⟩

noncomputable def terminalOuterOrderListing (vertices : FiniteListing C) (a : C) :
    FiniteListing (TerminalOuterOrder vertices a) :=
  rootedCycleOrderListing (subtypeListing (optionVertexListing vertices) (fun v => v ≠ some a)) ⟨none, by simp⟩

noncomputable def terminalOuterOrderEnd (vertices : FiniteListing C) (a : C) (order : TerminalOuterOrder vertices a) : Option C :=
  (orderedFanEnd (subtypeListing (optionVertexListing vertices) (fun v => v ≠ some a)) ⟨none, by simp⟩ order).val

theorem terminal_port_outer_flat_factor (vertices : FiniteListing C) (weight : C → Nat) (a : C) (exitWeight : Nat) :
    protectedMass exitWeight weight (some a) ^ ((optionVertexListing vertices).elements.length - 1) *
      ((subtypeListing (optionVertexListing vertices) (fun v => v ≠ some a)).elements.map
        (fun v => protectedMass exitWeight weight v.val)).prod =
      terminalExteriorMass vertices weight a * exitWeight := by
  let others := subtypeListing vertices (fun v => v ≠ a)
  have product := weighted_product_relabel
    (subtypeListing (optionVertexListing vertices) (fun v => v ≠ some a))
    (protectedBlockVertices others) (outerRootComplementLabels a)
    (fun v => protectedMass exitWeight weight v.val)
    (protectedMass exitWeight (fun v => weight v.val)) (by
      intro v
      rcases v with ⟨v, different⟩
      cases v <;> rfl)
  have simplified :
      ((subtypeListing (optionVertexListing vertices) (fun v => v ≠ some a)).elements.map
        (fun v => protectedMass exitWeight weight v.val)).prod =
      exitWeight * (others.elements.map (fun v => weight v.val)).prod :=
    product.trans (by simp only [protectedBlockVertices, List.map_cons, List.map_map,
      List.prod_cons, Function.comp_def, protectedMass])
  rw [simplified, option_vertex_listing_length, Nat.add_sub_cancel_left]
  change weight a ^ vertices.elements.length *
    (exitWeight * (others.elements.map (fun v => weight v.val)).prod) =
    (weight a ^ vertices.elements.length * (others.elements.map (fun v => weight v.val)).prod) * exitWeight
  simp only [Nat.mul_comm, Nat.mul_left_comm]

theorem terminal_port_outer_observed_mass (vertices : FiniteListing C) (weight : C → Nat)
    (a : C) (exitWeight : Nat) (observe : Option C → Nat) :
    ((flatTerminalGraphListing (optionVertexListing vertices) (some a) none).elements.map (fun graph =>
      graphMassWeight (optionVertexListing vertices) (protectedMass exitWeight weight) graph.val *
        observe (terminalPredecessor (optionVertexListing vertices) ⟨graph.val, graph.property.1⟩))).sum =
      terminalExteriorMass vertices weight a * exitWeight *
        ((terminalOuterOrderListing vertices a).elements.map
          (fun order => observe (terminalOuterOrderEnd vertices a order))).sum := by
  rw [flat_terminal_observed_mass (optionVertexListing vertices) (protectedMass exitWeight weight)
    (show (none : Option C) ≠ some a by simp), terminal_port_outer_flat_factor]
  rfl

theorem terminal_port_exit_outer_observed_mass (innerVertices : FiniteListing B) (outerVertices : FiniteListing C)
    (innerWeight : B → Nat) (outerWeight : C → Nat) (a : C) {entry b p : B}
    (inner : TwoRootTerminalGraph B entry b) (edge : inner.val p entry)
    (only : ∀ v, inner.val v entry → v = p) (observe : Sum B C → Nat) :
    ((productListing (allowedTerminalExitListing innerVertices inner.val entry)
      (flatTerminalGraphListing (optionVertexListing outerVertices) (some a) none)).elements.map
      (fun data => graphMassWeight (optionVertexListing outerVertices)
        (protectedMass (innerWeight data.1.val) outerWeight) data.2.val *
          observe (terminalSourcePort data.1.val
            (terminalPredecessor (optionVertexListing outerVertices) ⟨data.2.val, data.2.property.1⟩)))).sum =
      terminalExteriorMass outerVertices outerWeight a *
        ((terminalOuterOrderListing outerVertices a).elements.map (fun order =>
          innerWeight entry * observe (terminalSourcePort entry (terminalOuterOrderEnd outerVertices a order)) +
            innerWeight p * observe (terminalSourcePort p (terminalOuterOrderEnd outerVertices a order)))).sum := by
  rw [weighted_product_sum]
  have rows : ∀ exit : AllowedTerminalExit inner.val entry,
      ((flatTerminalGraphListing (optionVertexListing outerVertices) (some a) none).elements.map
        (fun outer => graphMassWeight (optionVertexListing outerVertices)
          (protectedMass (innerWeight exit.val) outerWeight) outer.val *
          observe (terminalSourcePort exit.val
            (terminalPredecessor (optionVertexListing outerVertices) ⟨outer.val, outer.property.1⟩)))).sum =
      terminalExteriorMass outerVertices outerWeight a *
        ((terminalOuterOrderListing outerVertices a).elements.map (fun order =>
          innerWeight exit.val * observe (terminalSourcePort exit.val (terminalOuterOrderEnd outerVertices a order)))).sum := by
    intro exit
    rw [terminal_port_outer_observed_mass outerVertices outerWeight a (innerWeight exit.val)
      (fun p => observe (terminalSourcePort exit.val p)), sum_map_mul_left_nat, Nat.mul_assoc]
  rw [congrArg List.sum (List.map_congr_left (fun exit _ => rows exit)), sum_map_mul_left_nat, sum_map_exchange]
  apply congrArg (fun value => terminalExteriorMass outerVertices outerWeight a * value)
  apply congrArg List.sum
  apply List.map_congr_left
  intro order _
  exact allowed_terminal_exit_weight_sum innerVertices
    (fun exit => innerWeight exit * observe (terminalSourcePort exit (terminalOuterOrderEnd outerVertices a order)))
    inner.property.loopless edge only

theorem terminal_fixed_block_observed_production (innerVertices : FiniteListing B) (outerVertices : FiniteListing C)
    (innerWeight : B → Nat) (outerWeight : C → Nat) (a : C) (b : B) (observe : Sum B C → Nat) :
    ((fixedBlockTerminalGraphListing innerVertices outerVertices a b).elements.map (fun graph =>
      graphMassWeight (sumListing innerVertices outerVertices) (Sum.elim innerWeight outerWeight) graph.val *
        observe (terminalPredecessor (sumListing innerVertices outerVertices) ⟨graph.val, graph.property.1⟩))).sum =
      ((terminalPortProductionListing innerVertices outerVertices a b).elements.map (fun data =>
        graphMassWeight innerVertices innerWeight data.snd.fst.val *
          (graphMassWeight (optionVertexListing outerVertices)
            (protectedMass (innerWeight data.snd.snd.1.val) outerWeight) data.snd.snd.2.val *
              observe (terminalSourcePort data.snd.snd.1.val
                (terminalPredecessor (optionVertexListing outerVertices)
                  ⟨data.snd.snd.2.val, data.snd.snd.2.property.1⟩))))).sum := by
  apply weighted_sum_relabel _ _ (terminalWeightedProductionLabels innerVertices outerVertices a b)
  intro graph
  let data := terminalPortProductionDecode innerVertices outerVertices a b graph
  have mass := terminal_port_production_mass innerVertices outerVertices innerWeight outerWeight a b data
  have predecessor := terminal_port_production_predecessor innerVertices outerVertices a b data
  change graphMassWeight (sumListing innerVertices outerVertices) (Sum.elim innerWeight outerWeight)
    (terminalPortProductionGraph innerVertices outerVertices a b
      (terminalPortProductionDecode innerVertices outerVertices a b graph)).val = _ at mass
  rw [terminal_port_production_graph_roundtrip] at mass
  change terminalPredecessor (sumListing innerVertices outerVertices)
    ⟨(terminalPortProductionGraph innerVertices outerVertices a b
      (terminalPortProductionDecode innerVertices outerVertices a b graph)).val, _⟩ = _ at predecessor
  rw [terminal_port_production_graph_roundtrip] at predecessor
  rw [mass, predecessor, Nat.mul_assoc]
  rfl

theorem terminal_fixed_block_observed_recurrence (innerVertices : FiniteListing B) (outerVertices : FiniteListing C)
    (innerWeight : B → Nat) (outerWeight : C → Nat) (a : C) (b : B) (observe : Sum B C → Nat) :
    ((fixedBlockTerminalGraphListing innerVertices outerVertices a b).elements.map (fun graph =>
      graphMassWeight (sumListing innerVertices outerVertices) (Sum.elim innerWeight outerWeight) graph.val *
        observe (terminalPredecessor (sumListing innerVertices outerVertices) ⟨graph.val, graph.property.1⟩))).sum =
      terminalExteriorMass outerVertices outerWeight a *
        (innerVertices.elements.map (fun entry => (innerVertices.elements.map (fun p =>
          terminalPredecessorMass innerVertices innerWeight entry b p *
            ((terminalOuterOrderListing outerVertices a).elements.map (fun order =>
              innerWeight entry * observe (terminalSourcePort entry (terminalOuterOrderEnd outerVertices a order)) +
                innerWeight p * observe (terminalSourcePort p (terminalOuterOrderEnd outerVertices a order)))).sum)).sum)).sum := by
  rw [terminal_fixed_block_observed_production]
  unfold terminalPortProductionListing
  rw [weighted_sigma_sum]
  have rows : ∀ entry, ((sigmaListing (twoRootTerminalGraphListing innerVertices entry b)
      (fun inner => productListing (allowedTerminalExitListing innerVertices inner.val entry)
        (flatTerminalGraphListing (optionVertexListing outerVertices) (some a) none))).elements.map
      (fun data => graphMassWeight innerVertices innerWeight data.fst.val *
        (graphMassWeight (optionVertexListing outerVertices)
          (protectedMass (innerWeight data.snd.1.val) outerWeight) data.snd.2.val *
            observe (terminalSourcePort data.snd.1.val
              (terminalPredecessor (optionVertexListing outerVertices) ⟨data.snd.2.val, data.snd.2.property.1⟩))))).sum =
      terminalExteriorMass outerVertices outerWeight a * (innerVertices.elements.map (fun p =>
        terminalPredecessorMass innerVertices innerWeight entry b p *
          ((terminalOuterOrderListing outerVertices a).elements.map (fun order =>
            innerWeight entry * observe (terminalSourcePort entry (terminalOuterOrderEnd outerVertices a order)) +
              innerWeight p * observe (terminalSourcePort p (terminalOuterOrderEnd outerVertices a order)))).sum)).sum := by
    intro entry
    rw [weighted_sigma_sum]
    have each : ∀ inner : TwoRootTerminalGraph B entry b,
        ((productListing (allowedTerminalExitListing innerVertices inner.val entry)
          (flatTerminalGraphListing (optionVertexListing outerVertices) (some a) none)).elements.map (fun data =>
          graphMassWeight innerVertices innerWeight inner.val *
            (graphMassWeight (optionVertexListing outerVertices)
              (protectedMass (innerWeight data.1.val) outerWeight) data.2.val *
                observe (terminalSourcePort data.1.val
                  (terminalPredecessor (optionVertexListing outerVertices) ⟨data.2.val, data.2.property.1⟩))))).sum =
        terminalExteriorMass outerVertices outerWeight a *
          (graphMassWeight innerVertices innerWeight inner.val *
            ((terminalOuterOrderListing outerVertices a).elements.map (fun order =>
              innerWeight entry * observe (terminalSourcePort entry (terminalOuterOrderEnd outerVertices a order)) +
                innerWeight (terminalPredecessor innerVertices inner) *
                  observe (terminalSourcePort (terminalPredecessor innerVertices inner)
                    (terminalOuterOrderEnd outerVertices a order)))).sum) := by
      intro inner
      rw [sum_map_mul_left_nat, terminal_port_exit_outer_observed_mass innerVertices outerVertices innerWeight outerWeight a
        inner (terminal_predecessor_edge innerVertices inner)
        (fun _ edge => terminal_predecessor_only innerVertices inner edge)]
      simp only [Nat.mul_left_comm]
    rw [congrArg List.sum (List.map_congr_left (fun inner _ => each inner)), sum_map_mul_left_nat]
    apply congrArg (fun value => terminalExteriorMass outerVertices outerWeight a * value)
    exact terminal_predecessor_mass_weighted innerVertices innerWeight entry b (fun p =>
      ((terminalOuterOrderListing outerVertices a).elements.map (fun order =>
        innerWeight entry * observe (terminalSourcePort entry (terminalOuterOrderEnd outerVertices a order)) +
          innerWeight p * observe (terminalSourcePort p (terminalOuterOrderEnd outerVertices a order)))).sum)
  rw [congrArg List.sum (List.map_congr_left (fun entry _ => rows entry)), sum_map_mul_left_nat]

end ReducibleFlow.Formal

