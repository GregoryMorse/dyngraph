module
public import StandaloneValidHeaderSubsetProfileWords

@[expose] public section

/-! Evaluate an ORIGINAL physical block-entry graph contribution in its
actual numeric inner/tail words. The full original inner graph family is
retained; its predecessor mass gives the two literal source exit cases. -/
namespace ReducibleFlow.Formal

variable {V : Type}

def terminalMassWordEndpoint (entry : Nat) (tail : List Nat) (predecessor : Nat)
    (observe : Nat → Nat) : Nat :=
  if tail = [] then
    (2 ^ entry - 1) * observe entry + (2 ^ predecessor - 1) * observe predecessor
  else Factorial (tail.length - 1) *
    ((2 ^ entry - 1 + (2 ^ predecessor - 1)) * (tail.map observe).sum)

theorem terminal_original_entry_mass_word_endpoint (vertices : FiniteListing V) (mass : V → Nat)
    {a b : V} (data : TerminalBlockEntryChoice a b) (observe : Nat → Nat) :
    terminalBlockEntryEndpointTerm vertices (fun vertex => 2 ^ mass vertex - 1)
      data.fst data.snd.val (fun vertex => observe (mass vertex)) =
      ((2 ^ mass a - 1) ^ ((terminalEntryTailMassWord vertices mass data).length + 1) *
        ((terminalEntryTailMassWord vertices mass data).map (fun value => 2 ^ value - 1)).prod) *
      (((blockListing vertices data.fst).elements.map (fun predecessor =>
        terminalPredecessorMass (blockListing vertices data.fst) (fun vertex => 2 ^ mass vertex.val - 1)
          data.snd.val ⟨b, data.fst.property.2⟩ predecessor *
        terminalMassWordEndpoint (mass data.snd.val.val) (terminalEntryTailMassWord vertices mass data)
          (mass predecessor.val) observe)).sum) := by
  let tail := subtypeListing (complementListing vertices data.fst)
    (fun vertex => vertex ≠ complementRoot data.fst)
  let word := terminalEntryTailMassWord vertices mass data
  have lengths : tail.elements.length = word.length := terminal_entry_tail_word_length vertices mass data
  have empty : tail.elements = [] ↔ word = [] := by
    constructor
    · intro zero
      have size : word.length = 0 := lengths.symm.trans (congrArg List.length zero)
      exact List.length_eq_zero_iff.mp size
    · intro zero
      have size : tail.elements.length = 0 := lengths.trans (congrArg List.length zero)
      exact List.length_eq_zero_iff.mp size
  rw [terminal_block_entry_endpoint_evaluation]
  dsimp only
  have factor := terminal_entry_original_exterior_mass_word vertices mass data
  simp only [complementRoot] at factor
  rw [factor]
  apply congrArg (fun value =>
    ((2 ^ mass a - 1) ^ (word.length + 1) * (word.map (fun value => 2 ^ value - 1)).prod) * value)
  apply congrArg List.sum
  apply List.map_congr_left
  intro predecessor _
  apply congrArg (fun value => terminalPredecessorMass (blockListing vertices data.fst)
    (fun vertex => 2 ^ mass vertex.val - 1) data.snd.val ⟨b, data.fst.property.2⟩ predecessor * value)
  change (if tail.elements = [] then _ else _) = terminalMassWordEndpoint _ word _ observe
  have observed := terminal_entry_tail_word_observer vertices mass data observe
  simp only [tail, complementRoot] at lengths observed
  simp only [terminalMassWordEndpoint, empty, lengths, observed]
  rfl

theorem terminal_original_entry_mass_word_graph_sum (vertices : FiniteListing V) (mass : V → Nat)
    {a b : V} (data : TerminalBlockEntryChoice a b) (observe : Nat → Nat) :
    terminalBlockEntryEndpointTerm vertices (fun vertex => 2 ^ mass vertex - 1)
      data.fst data.snd.val (fun vertex => observe (mass vertex)) =
      ((2 ^ mass a - 1) ^ ((terminalEntryTailMassWord vertices mass data).length + 1) *
        ((terminalEntryTailMassWord vertices mass data).map (fun value => 2 ^ value - 1)).prod) *
      (((twoRootTerminalGraphListing (blockListing vertices data.fst)
        data.snd.val ⟨b, data.fst.property.2⟩).elements.map (fun graph =>
        graphMassWeight (blockListing vertices data.fst) (fun vertex => 2 ^ mass vertex.val - 1) graph.val *
        terminalMassWordEndpoint (mass data.snd.val.val) (terminalEntryTailMassWord vertices mass data)
          (mass (terminalPredecessor (blockListing vertices data.fst) graph).val) observe)).sum) := by
  rw [terminal_original_entry_mass_word_endpoint]
  apply congrArg (fun value =>
    ((2 ^ mass a - 1) ^ ((terminalEntryTailMassWord vertices mass data).length + 1) *
      ((terminalEntryTailMassWord vertices mass data).map (fun value => 2 ^ value - 1)).prod) * value)
  exact (terminal_predecessor_mass_weighted (blockListing vertices data.fst)
    (fun vertex => 2 ^ mass vertex.val - 1) data.snd.val ⟨b, data.fst.property.2⟩
    (fun predecessor => terminalMassWordEndpoint (mass data.snd.val.val)
      (terminalEntryTailMassWord vertices mass data) (mass predecessor.val) observe)).symm

end ReducibleFlow.Formal

