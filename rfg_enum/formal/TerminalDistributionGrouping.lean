module
public import TerminalFlatOrders

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Any dependence on a terminal's first predecessor can be grouped
by the proved predecessor distribution, without inspecting the inner digraph again. -/
theorem terminal_predecessor_mass_weighted (vertices : FiniteListing V) (weight : V → Nat)
    (a b : V) (observe : V → Nat) :
    ((twoRootTerminalGraphListing vertices a b).elements.map (fun graph =>
      graphMassWeight vertices weight graph.val * observe (terminalPredecessor vertices graph))).sum =
      (vertices.elements.map (fun p => terminalPredecessorMass vertices weight a b p * observe p)).sum := by
  classical
  have expanded : (vertices.elements.map (fun p => terminalPredecessorMass vertices weight a b p * observe p)).sum =
      (vertices.elements.map (fun p =>
        ((twoRootTerminalGraphListing vertices a b).elements.map (fun graph =>
          (if terminalPredecessor vertices graph = p then graphMassWeight vertices weight graph.val else 0) *
            observe p)).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    unfold terminalPredecessorMass
    exact (sum_map_mul_right_nat _ _ _).symm
  rw [expanded, sum_map_exchange]
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  have terms := List.map_congr_left (l := vertices.elements) (f := fun p =>
    (if terminalPredecessor vertices graph = p then graphMassWeight vertices weight graph.val else 0) * observe p)
    (g := fun p => if p = terminalPredecessor vertices graph then
      graphMassWeight vertices weight graph.val * observe (terminalPredecessor vertices graph) else 0) (by
      intro p _
      by_cases same : p = terminalPredecessor vertices graph
      · simp [same]
      · simp only [if_neg same, if_neg (Ne.symm same), Nat.zero_mul])
  rw [terms]
  exact (sum_map_single_weight vertices.nodup _ (vertices.complete _) _).symm

end ReducibleFlow.Formal

