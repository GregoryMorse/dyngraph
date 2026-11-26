module
public import TerminalEntryProfileLabels

@[expose] public section

/-! Exact original inner terminal every-mass getter and exterior size,
product and observer bindings in the selected/complement mass words.
These are representation/count identities, not supplied callback models. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem terminal_entry_inner_original_class_count (vertices : FiniteListing V) (mass : V → Nat)
    {a b : V} (data : TerminalBlockEntryChoice a b) (p : Nat) :
    terminalPredecessorMassClass (blockListing vertices data.fst) (fun vertex => mass vertex.val)
      data.snd.val ⟨b, data.fst.property.2⟩ p =
      listTerminalPredecessorMassClass (mass data.snd.val.val) (mass b)
        (terminalEntryInnerMassWord vertices mass data) p := by
  have original := arbitrary_terminal_mass_class_sorted_state
    (blockListing vertices data.fst) (fun vertex => mass vertex.val)
    data.snd.val ⟨b, data.fst.property.2⟩
    (fun same => data.snd.property (congrArg Subtype.val same)) p
  rw [terminal_entry_inner_mass_word] at original
  exact original

theorem terminal_entry_tail_word_permutation (vertices : FiniteListing V) (mass : V → Nat)
    {a b : V} (data : TerminalBlockEntryChoice a b) :
    ((subtypeListing (complementListing vertices data.fst)
      (fun vertex => vertex ≠ complementRoot data.fst)).elements.map (fun vertex => mass vertex.val.val)).Perm
      (terminalEntryTailMassWord vertices mass data) :=
  (sorted_mass_list_permutation _).symm.trans (List.Perm.of_eq
    (terminal_entry_tail_mass_word vertices mass data))

theorem terminal_entry_tail_word_length (vertices : FiniteListing V) (mass : V → Nat)
    {a b : V} (data : TerminalBlockEntryChoice a b) :
    (subtypeListing (complementListing vertices data.fst)
      (fun vertex => vertex ≠ complementRoot data.fst)).elements.length =
      (terminalEntryTailMassWord vertices mass data).length := by
  have lengths := (terminal_entry_tail_word_permutation vertices mass data).length_eq
  rw [List.length_map] at lengths
  exact lengths

theorem terminal_entry_tail_word_observer (vertices : FiniteListing V) (mass : V → Nat)
    {a b : V} (data : TerminalBlockEntryChoice a b) (observe : Nat → Nat) :
    ((subtypeListing (complementListing vertices data.fst)
      (fun vertex => vertex ≠ complementRoot data.fst)).elements.map
        (fun vertex => observe (mass vertex.val.val))).sum =
      ((terminalEntryTailMassWord vertices mass data).map observe).sum := by
  have perm := (terminal_entry_tail_word_permutation vertices mass data).map observe
  rw [List.map_map] at perm
  exact permutation_sum_nat perm

theorem terminal_entry_tail_word_capacity_product (vertices : FiniteListing V) (mass : V → Nat)
    {a b : V} (data : TerminalBlockEntryChoice a b) :
    ((subtypeListing (complementListing vertices data.fst)
      (fun vertex => vertex ≠ complementRoot data.fst)).elements.map
        (fun vertex => 2 ^ mass vertex.val.val - 1)).prod =
      ((terminalEntryTailMassWord vertices mass data).map (fun value => 2 ^ value - 1)).prod := by
  have perm := (terminal_entry_tail_word_permutation vertices mass data).map (fun value => 2 ^ value - 1)
  rw [List.map_map] at perm
  exact permutation_product_nat perm

theorem terminal_entry_original_exterior_mass_word (vertices : FiniteListing V) (mass : V → Nat)
    {a b : V} (data : TerminalBlockEntryChoice a b) :
    terminalExteriorMass (complementListing vertices data.fst)
      (fun vertex => 2 ^ mass vertex.val - 1) (complementRoot data.fst) =
      (2 ^ mass a - 1) ^ ((terminalEntryTailMassWord vertices mass data).length + 1) *
        ((terminalEntryTailMassWord vertices mass data).map (fun value => 2 ^ value - 1)).prod := by
  have split := split_root_complement_size (complementListing vertices data.fst) (complementRoot data.fst)
  have positive := List.length_pos_of_mem
    ((complementListing vertices data.fst).complete (complementRoot data.fst))
  rw [terminal_entry_tail_word_length vertices mass data] at split
  have size : (complementListing vertices data.fst).elements.length =
      (terminalEntryTailMassWord vertices mass data).length + 1 := by omega
  unfold terminalExteriorMass
  rw [size, terminal_entry_tail_word_capacity_product]
  rfl

end ReducibleFlow.Formal

