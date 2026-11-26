module
public import TerminalBlockPartition
public import ConeBlockRecurrence
public import HeaderCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def TerminalBlockContribution (r k : Nat) : Nat :=
  if k = 0 then 0 else 2 * Factorial k * 3 ^ (k - 1) * Factorial (r - k)

theorem singleton_terminal_graph_empty (vertices : FiniteListing V) (b : V)
    (size : vertices.elements.length = 1) (entry : V) :
    finiteCardinality ⟨twoRootTerminalGraphListing vertices entry b⟩ = 0 := by
  obtain ⟨v, labels⟩ := List.length_eq_one_iff.mp size
  have entryEq : entry = v := by simpa only [labels, List.mem_singleton] using vertices.complete entry
  have bEq : b = v := by simpa only [labels, List.mem_singleton] using vertices.complete b
  have equal : entry = b := entryEq.trans bEq.symm
  rw [equal]
  exact terminal_graph_equal_marks_count vertices b

/-- Evaluate one canonical block using proved counts of smaller actual
terminal graph families. The singleton fiber is proved empty. -/
theorem terminal_selected_block_evaluate (vertices : FiniteListing V) {a b : V}
    (block : TerminalBlock V a b)
    (innerCounts : ∀ entry : {v : V // block.val v}, entry ≠ ⟨b, block.property.2⟩ →
      finiteCardinality ⟨twoRootTerminalGraphListing (subtypeListing vertices block.val)
        entry ⟨b, block.property.2⟩⟩ =
      Factorial ((subtypeListing vertices block.val).elements.length - 2) *
        3 ^ ((subtypeListing vertices block.val).elements.length - 2)) :
    finiteCardinality ⟨selectedBlockTerminalGraphListing vertices a b block.val⟩ =
      TerminalBlockContribution (vertices.elements.length - 2) (anchoredBlockTag vertices block).val := by
  classical
  let inside := blockListing vertices block
  let outside := complementListing vertices block
  let k := (anchoredBlockTag vertices block).val
  have size : inside.elements.length = k + 1 := (anchored_block_tag_size vertices block).symm
  have complement := anchored_block_complement_size vertices block
  have complementIndex : outside.elements.length - 1 = vertices.elements.length - 2 - k := by
    change outside.elements.length = vertices.elements.length - inside.elements.length at complement
    omega
  rw [selected_terminal_block_count_split vertices block.val block.property.1 block.property.2]
  by_cases zero : k = 0
  · have singleton : inside.elements.length = 1 := by omega
    rw [terminal_fixed_block_count inside outside ⟨a, block.property.1⟩ ⟨b, block.property.2⟩]
    have rows : (fun entry : {v : V // block.val v} =>
        finiteCardinality ⟨twoRootTerminalGraphListing inside entry ⟨b, block.property.2⟩⟩) =
        (fun _ => 0) := funext (singleton_terminal_graph_empty inside _ singleton)
    rw [rows, sum_map_zero_weights, Nat.zero_mul]
    exact (show TerminalBlockContribution (vertices.elements.length - 2) k = 0 by
      simp [TerminalBlockContribution, zero]).symm
  · obtain ⟨entry, distinct⟩ := finite_listing_has_other inside (by omega) ⟨b, block.property.2⟩
    rw [terminal_fixed_block_count_by_marks inside outside ⟨a, block.property.1⟩ distinct,
      innerCounts entry distinct]
    have innerIndex : inside.elements.length - 2 = k - 1 := by omega
    have choices : inside.elements.length - 1 = k := by omega
    have factorial : k * Factorial (k - 1) = Factorial k := by
      have successor : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨j, same⟩ := successor
      rw [same, Nat.add_sub_cancel, Factorial]
    change (inside.elements.length - 1) * (Factorial (inside.elements.length - 2) *
      3 ^ (inside.elements.length - 2)) * (2 * Factorial (outside.elements.length - 1)) = _
    rw [choices, innerIndex, complementIndex]
    change k * (Factorial (k - 1) * 3 ^ (k - 1)) *
      (2 * Factorial (vertices.elements.length - 2 - k)) = _
    unfold TerminalBlockContribution
    rw [if_neg zero]
    calc
      k * (Factorial (k - 1) * 3 ^ (k - 1)) *
          (2 * Factorial (vertices.elements.length - 2 - k)) =
          2 * (k * Factorial (k - 1)) * 3 ^ (k - 1) *
            Factorial (vertices.elements.length - 2 - k) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = _ := by rw [factorial]

/-- This size grouping uses the proved binomial multiplicity of every
anchored subset, including the empty-contribution singleton block. -/
theorem terminal_block_contribution_sum (vertices : FiniteListing V) {a b : V} (away : b ≠ a) :
    ((terminalBlockListing vertices a b).elements.map (fun block =>
      TerminalBlockContribution (vertices.elements.length - 2) (anchoredBlockTag vertices block).val)).sum =
      ((finListing (vertices.elements.length - 1)).elements.map (fun k =>
        Binomial (vertices.elements.length - 2) k.val *
          TerminalBlockContribution (vertices.elements.length - 2) k.val)).sum := by
  classical
  have grouped := finite_weighted_grouping (anchoredBlockListing vertices a b).elements
    (finListing (vertices.elements.length - 1)) (anchoredBlockTag vertices)
    (fun k => TerminalBlockContribution (vertices.elements.length - 2) k.val)
  change ((anchoredBlockListing vertices a b).elements.map (fun block =>
    TerminalBlockContribution (vertices.elements.length - 2) (anchoredBlockTag vertices block).val)).sum = _
  rw [grouped]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  rw [anchored_block_tag_filter_count vertices a b away]

end ReducibleFlow.Formal

