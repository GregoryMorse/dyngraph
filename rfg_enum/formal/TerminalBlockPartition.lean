module
public import TerminalSelectedBlocks

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev NonflatTerminalGraph (V : Type u) (a b : V) :=
  {E : V → V → Prop // TwoRootTerminal E a b ∧ ¬ Acyclic (deleteVertex E a)}

noncomputable def nonflatTerminalGraphListing (vertices : FiniteListing V) (a b : V) :
    FiniteListing (NonflatTerminalGraph V a b) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _

abbrev TerminalBlock (V : Type u) (a b : V) := AnchoredBlock V a b

noncomputable def terminalBlockListing (vertices : FiniteListing V) (a b : V) :
    FiniteListing (TerminalBlock V a b) :=
  subtypeListing (predicateListing vertices.elements vertices.complete) _

abbrev BlockedTerminalGraph (V : Type u) (a b : V) :=
  Σ block : TerminalBlock V a b, SelectedBlockTerminalGraph V a b block.val

noncomputable def blockedTerminalGraphListing (vertices : FiniteListing V) (a b : V) :
    FiniteListing (BlockedTerminalGraph V a b) :=
  sigmaListing (terminalBlockListing vertices a b)
    (fun block => selectedBlockTerminalGraphListing vertices a b block.val)

def terminalCanonicalBlock {a b : V} (graph : NonflatTerminalGraph V a b) : TerminalBlock V a b :=
  ⟨DeletedSCC graph.val a b, fun member => member.1 rfl,
    Ne.symm graph.property.1.distinct, Reach.refl, Reach.refl⟩

def terminalBlockEncode {a b : V} (graph : NonflatTerminalGraph V a b) : BlockedTerminalGraph V a b :=
  ⟨terminalCanonicalBlock graph, graph.val, graph.property.1, graph.property.2, rfl⟩

def terminalBlockDecode {a b : V} (data : BlockedTerminalGraph V a b) : NonflatTerminalGraph V a b :=
  ⟨data.snd.val, data.snd.property.1, data.snd.property.2.1⟩

theorem terminal_block_graph_roundtrip {a b : V} (graph : NonflatTerminalGraph V a b) :
    terminalBlockDecode (terminalBlockEncode graph) = graph := Subtype.ext rfl

theorem terminal_block_data_roundtrip {a b : V} (data : BlockedTerminalGraph V a b) :
    terminalBlockEncode (terminalBlockDecode data) = data := by
  rcases data with ⟨⟨S, outside, inside⟩, ⟨E, terminal, nonflat, component⟩⟩
  cases component
  rfl

/-- The actual deleted-root SCC is a canonical key. Summing these
fibers counts every nonflat terminal graph once and only once. -/
theorem terminal_nonflat_block_sum (vertices : FiniteListing V) (a b : V) :
    finiteCardinality ⟨nonflatTerminalGraphListing vertices a b⟩ =
      ((terminalBlockListing vertices a b).elements.map (fun block =>
        finiteCardinality ⟨selectedBlockTerminalGraphListing vertices a b block.val⟩)).sum := by
  have count := cardinality_bijection ⟨nonflatTerminalGraphListing vertices a b⟩
    ⟨blockedTerminalGraphListing vertices a b⟩ terminalBlockEncode terminalBlockDecode
    terminal_block_graph_roundtrip terminal_block_data_roundtrip
  exact count.trans (cardinality_sigma (terminalBlockListing vertices a b)
    (fun block => ⟨selectedBlockTerminalGraphListing vertices a b block.val⟩) _)

noncomputable def terminalFlatSplit {a b : V} (graph : TwoRootTerminalGraph V a b) :
    Sum (FlatTerminalGraph V a b) (NonflatTerminalGraph V a b) := by
  classical
  exact if flat : Acyclic (deleteVertex graph.val a) then .inl ⟨graph.val, graph.property, flat⟩
    else .inr ⟨graph.val, graph.property, flat⟩

def terminalFlatMerge {a b : V} : Sum (FlatTerminalGraph V a b) (NonflatTerminalGraph V a b) →
    TwoRootTerminalGraph V a b
  | .inl graph => ⟨graph.val, graph.property.1⟩
  | .inr graph => ⟨graph.val, graph.property.1⟩

theorem terminal_flat_merge_split {a b : V} (graph : TwoRootTerminalGraph V a b) :
    terminalFlatMerge (terminalFlatSplit graph) = graph := by
  classical
  unfold terminalFlatSplit
  split <;> apply Subtype.ext <;> rfl

theorem terminal_flat_split_merge {a b : V}
    (data : Sum (FlatTerminalGraph V a b) (NonflatTerminalGraph V a b)) :
    terminalFlatSplit (terminalFlatMerge data) = data := by
  classical
  cases data with
  | inl graph =>
    change terminalFlatSplit (⟨graph.val, graph.property.1⟩ : TwoRootTerminalGraph V a b) = Sum.inl graph
    unfold terminalFlatSplit
    rw [dif_pos graph.property.2]
  | inr graph =>
    change terminalFlatSplit (⟨graph.val, graph.property.1⟩ : TwoRootTerminalGraph V a b) = Sum.inr graph
    unfold terminalFlatSplit
    rw [dif_neg graph.property.2]

theorem terminal_graph_count_flat_nonflat (vertices : FiniteListing V) (a b : V) :
    finiteCardinality ⟨twoRootTerminalGraphListing vertices a b⟩ =
      finiteCardinality ⟨flatTerminalGraphListing vertices a b⟩ +
        finiteCardinality ⟨nonflatTerminalGraphListing vertices a b⟩ := by
  have count := cardinality_bijection ⟨twoRootTerminalGraphListing vertices a b⟩
    ⟨sumListing (flatTerminalGraphListing vertices a b) (nonflatTerminalGraphListing vertices a b)⟩
    terminalFlatSplit terminalFlatMerge terminal_flat_merge_split terminal_flat_split_merge
  exact count.trans (cardinality_sum _ _ _)

theorem terminal_graph_count_block_recurrence (vertices : FiniteListing V) {a b : V} (away : b ≠ a) :
    finiteCardinality ⟨twoRootTerminalGraphListing vertices a b⟩ =
      Factorial (vertices.elements.length - 2) +
        ((terminalBlockListing vertices a b).elements.map (fun block =>
          finiteCardinality ⟨selectedBlockTerminalGraphListing vertices a b block.val⟩)).sum := by
  rw [terminal_graph_count_flat_nonflat vertices a b, flat_terminal_graph_factorial vertices away,
    terminal_nonflat_block_sum vertices a b]

end ReducibleFlow.Formal

