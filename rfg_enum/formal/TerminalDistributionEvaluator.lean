module
public import TerminalEndpointRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u

open Classical

noncomputable def terminalPredecessorEvaluator : Nat → {V : Type u} →
    FiniteListing V → (V → Nat) → V → V → V → Nat
  | 0, _, _, _, _, _, _ => 0
  | fuel + 1, _, vertices, weight, a, b, p =>
    if away : b ≠ a then
      terminalFlatEndpointValue vertices weight away (fun v => if v = p then 1 else 0) +
        ((terminalBlockListing vertices a b).elements.map (fun block =>
          terminalBlockEndpointKernel vertices weight block
            (fun entry q => terminalPredecessorEvaluator fuel (blockListing vertices block)
              (fun v => weight v.val) entry ⟨b, block.property.2⟩ q)
            (fun v => if v = p then 1 else 0))).sum
    else 0

theorem terminal_predecessor_evaluator_exact (fuel : Nat) :
    ∀ (V : Type u) (vertices : FiniteListing V) (weight : V → Nat) (a b p : V),
      vertices.elements.length ≤ fuel →
      terminalPredecessorEvaluator fuel vertices weight a b p =
        terminalPredecessorMass vertices weight a b p := by
  induction fuel with
  | zero =>
    intro V vertices weight a b p bound
    have positive := List.length_pos_of_mem (vertices.complete a)
    omega
  | succ fuel ih =>
    intro V vertices weight a b p bound
    by_cases away : b ≠ a
    · rw [terminalPredecessorEvaluator, dif_pos away,
        terminal_predecessor_endpoint_recurrence vertices weight away p]
      apply congrArg (fun x =>
        terminalFlatEndpointValue vertices weight away (fun v => if v = p then 1 else 0) + x)
      apply congrArg List.sum
      apply List.map_congr_left
      intro block _
      have smaller : (blockListing vertices block).elements.length ≤ fuel := by
        have strict := terminal_distribution_inner_smaller vertices block
        omega
      have children :
          (fun entry q => terminalPredecessorEvaluator fuel (blockListing vertices block)
            (fun v => weight v.val) entry ⟨b, block.property.2⟩ q) =
          (fun entry q => terminalPredecessorMass (blockListing vertices block)
            (fun v => weight v.val) entry ⟨b, block.property.2⟩ q) := by
        funext entry q
        exact ih _ _ _ entry ⟨b, block.property.2⟩ q smaller
      rw [children]
    · have equal : b = a := Classical.not_not.mp away
      rw [terminalPredecessorEvaluator, dif_neg away, equal,
        terminal_predecessor_equal_marks_zero]

noncomputable def terminalPredecessorCompiler {V : Type u} (vertices : FiniteListing V)
    (weight : V → Nat) (a b p : V) : Nat :=
  terminalPredecessorEvaluator vertices.elements.length vertices weight a b p

theorem terminal_predecessor_compiler_exact {V : Type u} (vertices : FiniteListing V)
    (weight : V → Nat) (a b p : V) :
    terminalPredecessorCompiler vertices weight a b p =
      terminalPredecessorMass vertices weight a b p :=
  terminal_predecessor_evaluator_exact vertices.elements.length V vertices weight a b p (Nat.le_refl _)

theorem terminal_compiler_total_exact {V : Type u} (vertices : FiniteListing V)
    (weight : V → Nat) (a b : V) :
    (vertices.elements.map (terminalPredecessorCompiler vertices weight a b)).sum =
      twoRootTerminalMass vertices weight a b := by
  have values : vertices.elements.map (terminalPredecessorCompiler vertices weight a b) =
      vertices.elements.map (terminalPredecessorMass vertices weight a b) :=
    List.map_congr_left (fun p _ => terminal_predecessor_compiler_exact vertices weight a b p)
  rw [values]
  exact terminal_predecessor_mass_total vertices weight a b

end ReducibleFlow.Formal

