module
public import TerminalEntrySubsetCoordinates

@[expose] public section

/-! Whole ORIGINAL nonflat terminal graph count reindexed by entry and
remaining original-position subset. The entry b contributes zero by the
actual equal-root graph family, so the source's ordinary-entry loop is
obtained without deleting a nonzero mathematical term. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def terminalBlockEntryEndpointTerm (vertices : FiniteListing V) (weight : V → Nat)
    {a b : V} (block : TerminalBlock V a b) (entry : BlockLabel block) (observe : V → Nat) : Nat :=
  let inside := blockListing vertices block
  let outside := complementListing vertices block
  let first : ComplementLabel block := ⟨a, block.property.1⟩
  let outer := subtypeListing (optionVertexListing outside) (fun v => v ≠ some first)
  let root : {v : Option (ComplementLabel block) // v ≠ some first} := ⟨none, by simp⟩
  terminalExteriorMass outside (fun v => weight v.val) first *
    (inside.elements.map (fun predecessor =>
      terminalPredecessorMass inside (fun v => weight v.val) entry ⟨b, block.property.2⟩ predecessor *
        wordEndpointSum
          (@List.erase _ (@instBEqOfDecidableEq _ (Classical.typeDecidableEq _)) outer.elements root)
          root (fun endpoint =>
            weight entry.val * observe (predicateMerge (terminalSourcePort entry endpoint.val)) +
            weight predecessor.val * observe (predicateMerge (terminalSourcePort predecessor endpoint.val))))).sum

theorem terminal_block_endpoint_entry_sum (vertices : FiniteListing V) (weight : V → Nat)
    {a b : V} (block : TerminalBlock V a b) (observe : V → Nat) :
    terminalBlockEndpointKernel vertices weight block
      (fun entry predecessor => terminalPredecessorMass (blockListing vertices block)
        (fun v => weight v.val) entry ⟨b, block.property.2⟩ predecessor) observe =
      ((blockListing vertices block).elements.map (fun entry =>
        terminalBlockEntryEndpointTerm vertices weight block entry observe)).sum := by
  unfold terminalBlockEndpointKernel terminalBlockEntryEndpointTerm
  rw [sum_map_mul_left_nat]

theorem terminal_block_endpoint_equal_entry_zero (vertices : FiniteListing V) (weight : V → Nat)
    {a b : V} (block : TerminalBlock V a b) (observe : V → Nat) :
    terminalBlockEntryEndpointTerm vertices weight block ⟨b, block.property.2⟩ observe = 0 := by
  unfold terminalBlockEntryEndpointTerm
  simp only [terminal_predecessor_equal_marks_zero, Nat.zero_mul, sum_map_zero_weights, Nat.mul_zero]

theorem terminal_block_endpoint_distinct_entries (vertices : FiniteListing V) (weight : V → Nat)
    {a b : V} (block : TerminalBlock V a b) (observe : V → Nat) :
    ((blockListing vertices block).elements.map (fun entry =>
      terminalBlockEntryEndpointTerm vertices weight block entry observe)).sum =
      ((subtypeListing (blockListing vertices block) (fun entry => entry.val ≠ b)).elements.map
        (fun entry => terminalBlockEntryEndpointTerm vertices weight block entry.val observe)).sum := by
  classical
  rw [weighted_subtype_sum (blockListing vertices block) (fun entry => entry.val ≠ b)
    (fun entry => terminalBlockEntryEndpointTerm vertices weight block entry observe)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  by_cases distinct : entry.val ≠ b
  · rw [ite_eq_left distinct]
  · have same : entry = (⟨b, block.property.2⟩ : BlockLabel block) :=
      Subtype.ext (Classical.not_not.mp distinct)
    rw [ite_eq_right distinct, same, terminal_block_endpoint_equal_entry_zero]

theorem terminal_nonflat_original_entry_subset_sum (vertices : FiniteListing V) (weight : V → Nat)
    (a b : V) (different : a ≠ b) (observe : V → Nat) :
    ((nonflatTerminalGraphListing vertices a b).elements.map (fun graph =>
      graphMassWeight vertices weight graph.val *
        observe (terminalPredecessor vertices ⟨graph.val, graph.property.1⟩))).sum =
      ((terminalEntrySubsetChoiceListing vertices a b).elements.map (fun data =>
        let original := terminalEntrySubsetToBlock different data
        terminalBlockEntryEndpointTerm vertices weight original.fst original.snd.val observe)).sum := by
  have blocks :
      ((nonflatTerminalGraphListing vertices a b).elements.map (fun graph =>
        graphMassWeight vertices weight graph.val *
          observe (terminalPredecessor vertices ⟨graph.val, graph.property.1⟩))).sum =
      ((terminalBlockListing vertices a b).elements.map (fun block =>
        terminalBlockEndpointKernel vertices weight block
          (fun entry predecessor => terminalPredecessorMass (blockListing vertices block)
            (fun v => weight v.val) entry ⟨b, block.property.2⟩ predecessor) observe)).sum := by
    rw [terminal_nonflat_block_observed_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro block _
    rw [← terminal_block_observed_endpoint_kernel]
    rw [selected_terminal_block_observed_split vertices weight block.val block.property.1 block.property.2]
    exact terminal_fixed_block_observed_recurrence _ _ _ _ _ _ (fun value => observe (predicateMerge value))
  refine blocks.trans ?_
  have grouped :
      ((terminalBlockListing vertices a b).elements.map (fun block =>
        terminalBlockEndpointKernel vertices weight block
          (fun entry predecessor => terminalPredecessorMass (blockListing vertices block)
            (fun v => weight v.val) entry ⟨b, block.property.2⟩ predecessor) observe)).sum =
      ((terminalBlockEntryChoiceListing vertices a b).elements.map (fun data =>
        terminalBlockEntryEndpointTerm vertices weight data.fst data.snd.val observe)).sum := by
    rw [terminalBlockEntryChoiceListing, weighted_sigma_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro block _
    rw [terminal_block_endpoint_entry_sum, terminal_block_endpoint_distinct_entries]
  exact grouped.trans (terminal_block_entry_subset_whole_sum vertices a b different _)

end ReducibleFlow.Formal

