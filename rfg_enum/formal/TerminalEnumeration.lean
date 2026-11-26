module
public import TerminalFactorialAlgebra

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem distinct_marks_listing_size (vertices : FiniteListing V) {a b : V} (away : b ≠ a) :
    2 ≤ vertices.elements.length := by
  have nodup : [a, b].Nodup := by simp [Ne.symm away]
  have bound := nodup.length_le_of_subset (fun v member => vertices.complete v)
  simpa only [List.length_cons, List.length_nil] using bound

/-- Enumeration of the actual two-protected-root terminal graph family.
The induction uses its canonical SCC partition, the proved two-port
production bijection, and the binomial counts of all selected blocks. -/
theorem two_root_terminal_graph_factorial (vertices : FiniteListing V) {a b : V} (away : b ≠ a) :
    finiteCardinality ⟨twoRootTerminalGraphListing vertices a b⟩ =
      Factorial (vertices.elements.length - 2) * 3 ^ (vertices.elements.length - 2) := by
  have all : ∀ n, ∀ (W : Type u) (labels : FiniteListing W), labels.elements.length = n →
      ∀ a b : W, b ≠ a → finiteCardinality ⟨twoRootTerminalGraphListing labels a b⟩ =
        Factorial (labels.elements.length - 2) * 3 ^ (labels.elements.length - 2) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro W labels total a b distinct
      have minimum := distinct_marks_listing_size labels distinct
      have evaluations : ∀ block : TerminalBlock W a b,
          finiteCardinality ⟨selectedBlockTerminalGraphListing labels a b block.val⟩ =
            TerminalBlockContribution (labels.elements.length - 2) (anchoredBlockTag labels block).val := by
        intro block
        apply terminal_selected_block_evaluate labels block
        intro entry different
        have bound := anchored_block_size_bounded labels block
        have shorter : (subtypeListing labels block.val).elements.length < n := by
          change (subtypeListing labels block.val).elements.length ≤ labels.elements.length - 1 at bound
          omega
        exact ih (subtypeListing labels block.val).elements.length shorter
          {v : W // block.val v} (subtypeListing labels block.val) rfl
          entry ⟨b, block.property.2⟩ (Ne.symm different)
      rw [terminal_graph_count_block_recurrence labels distinct,
        congrArg List.sum (List.map_congr_left (fun block _ => evaluations block)),
        terminal_block_contribution_sum labels distinct]
      have index : labels.elements.length - 1 = (labels.elements.length - 2) + 1 := by omega
      rw [index]
      exact terminal_flat_plus_nested_factorial (labels.elements.length - 2)
  exact all vertices.elements.length V vertices rfl a b away

end ReducibleFlow.Formal

