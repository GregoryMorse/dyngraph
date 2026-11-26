module
public import TerminalExitMass
public import TerminalProductionCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {B : Type u} {C : Type w}

def outerRootComplementLabels (a : C) :
    LabelIso {v : Option C // v ≠ some a} (Option {v : C // v ≠ a}) where
  forward := fun v => match v with
    | ⟨none, _⟩ => none
    | ⟨some v, different⟩ => some ⟨v, fun same => different (congrArg some same)⟩
  backward := fun v => match v with
    | none => ⟨none, by simp⟩
    | some v => ⟨some v.val, fun same => v.property (Option.some.inj same)⟩
  left_inverse := fun v => by rcases v with ⟨v, different⟩; cases v <;> rfl
  right_inverse := fun v => by cases v <;> rfl

noncomputable def terminalExteriorMass (vertices : FiniteListing C) (weight : C → Nat) (a : C) : Nat :=
  weight a ^ vertices.elements.length *
    ((subtypeListing vertices (fun v => v ≠ a)).elements.map (fun v => weight v.val)).prod

/-- The exterior fan uses the exit capacity once. All other source
capacities come from actual exterior labels, with no anonymous multiplicity. -/
theorem terminal_port_outer_graph_weight (vertices : FiniteListing C) (weight : C → Nat)
    (a : C) (exitWeight : Nat) (graph : FlatTerminalGraph (Option C) (some a) none) :
    graphMassWeight (optionVertexListing vertices) (protectedMass exitWeight weight) graph.val =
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
  rw [flat_terminal_graph_weight, simplified, option_vertex_listing_length, Nat.add_sub_cancel_left]
  change weight a ^ vertices.elements.length *
    (exitWeight * (others.elements.map (fun v => weight v.val)).prod) =
    (weight a ^ vertices.elements.length * (others.elements.map (fun v => weight v.val)).prod) * exitWeight
  simp only [Nat.mul_comm, Nat.mul_left_comm]

theorem terminal_port_outer_mass_sum (vertices : FiniteListing C) (weight : C → Nat)
    (a : C) (exitWeight : Nat) :
    ((flatTerminalGraphListing (optionVertexListing vertices) (some a) none).elements.map
      (fun graph => graphMassWeight (optionVertexListing vertices)
        (protectedMass exitWeight weight) graph.val)).sum =
      Factorial (vertices.elements.length - 1) * terminalExteriorMass vertices weight a * exitWeight := by
  have weights := congrArg List.sum (List.map_congr_left
    (l := (flatTerminalGraphListing (optionVertexListing vertices) (some a) none).elements)
    (fun graph _ => terminal_port_outer_graph_weight vertices weight a exitWeight graph))
  rw [weights, sum_map_constant]
  have size := terminal_port_outer_count vertices a
  rw [cardinality_from_listing _ (flatTerminalGraphListing (optionVertexListing vertices) (some a) none)] at size
  rw [size, Nat.mul_assoc]

theorem terminal_port_exit_outer_mass_sum (innerVertices : FiniteListing B) (outerVertices : FiniteListing C)
    (innerWeight : B → Nat) (outerWeight : C → Nat) (a : C) {entry b p : B}
    (inner : TwoRootTerminalGraph B entry b) (edge : inner.val p entry)
    (only : ∀ v, inner.val v entry → v = p) :
    ((productListing (allowedTerminalExitListing innerVertices inner.val entry)
      (flatTerminalGraphListing (optionVertexListing outerVertices) (some a) none)).elements.map
      (fun data => graphMassWeight (optionVertexListing outerVertices)
        (protectedMass (innerWeight data.1.val) outerWeight) data.2.val)).sum =
      Factorial (outerVertices.elements.length - 1) * terminalExteriorMass outerVertices outerWeight a *
        (innerWeight entry + innerWeight p) := by
  rw [weighted_product_sum]
  have weights := congrArg List.sum (List.map_congr_left
    (l := (allowedTerminalExitListing innerVertices inner.val entry).elements)
    (fun exit _ => terminal_port_outer_mass_sum outerVertices outerWeight a (innerWeight exit.val)))
  rw [weights, sum_map_mul_left_nat,
    allowed_terminal_exit_weight_sum innerVertices innerWeight inner.property.loopless edge only]

end ReducibleFlow.Formal

