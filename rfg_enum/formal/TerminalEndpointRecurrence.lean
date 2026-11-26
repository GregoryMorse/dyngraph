module
public import RootedEndpointSums
public import TerminalMassDistribution

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def terminalFlatEndpointValue (vertices : FiniteListing V) (weight : V → Nat)
    {a b : V} (away : b ≠ a) (observe : V → Nat) : Nat :=
  let other := subtypeListing vertices (fun v => v ≠ a)
  let root : {v : V // v ≠ a} := ⟨b, away⟩
  (weight a ^ (vertices.elements.length - 1) *
    (other.elements.map (fun v => weight v.val)).prod) *
    wordEndpointSum (@List.erase _ (@instBEqOfDecidableEq _ (Classical.typeDecidableEq _))
      other.elements root) root (fun v => observe v.val)

noncomputable def terminalBlockEndpointKernel (vertices : FiniteListing V) (weight : V → Nat)
    {a b : V} (block : TerminalBlock V a b)
    (child : {v : V // block.val v} → {v : V // block.val v} → Nat)
    (observe : V → Nat) : Nat :=
  let inside := blockListing vertices block
  let outside := complementListing vertices block
  let first : {v : V // ¬ block.val v} := ⟨a, block.property.1⟩
  let outer := subtypeListing (optionVertexListing outside) (fun v => v ≠ some first)
  let root : {v : Option {v : V // ¬ block.val v} // v ≠ some first} := ⟨none, by simp⟩
  terminalExteriorMass outside (fun v => weight v.val) first *
    (inside.elements.map (fun entry => (inside.elements.map (fun p =>
      child entry p * wordEndpointSum
        (@List.erase _ (@instBEqOfDecidableEq _ (Classical.typeDecidableEq _)) outer.elements root)
        root (fun endpoint =>
        weight entry.val * observe (predicateMerge (terminalSourcePort entry endpoint.val)) +
        weight p.val * observe (predicateMerge (terminalSourcePort p endpoint.val))))).sum)).sum

theorem terminal_block_observed_endpoint_kernel (vertices : FiniteListing V) (weight : V → Nat)
    {a b : V} (block : TerminalBlock V a b) (observe : V → Nat) :
    terminalBlockObservedTerm vertices weight block observe =
      terminalBlockEndpointKernel vertices weight block
        (fun entry p => terminalPredecessorMass (blockListing vertices block)
          (fun v => weight v.val) entry ⟨b, block.property.2⟩ p) observe := by
  unfold terminalBlockObservedTerm terminalBlockEndpointKernel
  apply congrArg (fun x => terminalExteriorMass (complementListing vertices block)
    (fun v => weight v.val) ⟨a, block.property.1⟩ * x)
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  apply congrArg (fun x => terminalPredecessorMass (blockListing vertices block)
    (fun v => weight v.val) entry ⟨b, block.property.2⟩ p * x)
  exact rooted_cycle_order_endpoint_sum
    (subtypeListing (optionVertexListing (complementListing vertices block))
      (fun v => v ≠ some (⟨a, block.property.1⟩ : {v : V // ¬ block.val v})))
    ⟨none, by simp⟩ (fun endpoint =>
      weight entry.val * observe (predicateMerge (terminalSourcePort entry endpoint.val)) +
      weight p.val * observe (predicateMerge (terminalSourcePort p endpoint.val)))

theorem two_root_terminal_endpoint_recurrence (vertices : FiniteListing V) (weight : V → Nat)
    {a b : V} (away : b ≠ a) (observe : V → Nat) :
    ((twoRootTerminalGraphListing vertices a b).elements.map (fun graph =>
      graphMassWeight vertices weight graph.val * observe (terminalPredecessor vertices graph))).sum =
      terminalFlatEndpointValue vertices weight away observe +
      ((terminalBlockListing vertices a b).elements.map (fun block =>
        terminalBlockEndpointKernel vertices weight block
          (fun entry p => terminalPredecessorMass (blockListing vertices block)
            (fun v => weight v.val) entry ⟨b, block.property.2⟩ p) observe)).sum := by
  rw [two_root_terminal_observed_recurrence vertices weight away observe,
    rooted_cycle_order_endpoint_sum (subtypeListing vertices (fun v => v ≠ a))
      ⟨b, away⟩ (fun v => observe v.val)]
  apply congrArg (fun x => terminalFlatEndpointValue vertices weight away observe + x)
  apply congrArg List.sum
  exact List.map_congr_left (fun block _ =>
    terminal_block_observed_endpoint_kernel vertices weight block observe)

theorem terminal_predecessor_endpoint_recurrence (vertices : FiniteListing V) (weight : V → Nat)
    {a b : V} (away : b ≠ a) (p : V) :
    terminalPredecessorMass vertices weight a b p =
      terminalFlatEndpointValue vertices weight away (fun v => if v = p then 1 else 0) +
      ((terminalBlockListing vertices a b).elements.map (fun block =>
        terminalBlockEndpointKernel vertices weight block
          (fun entry q => terminalPredecessorMass (blockListing vertices block)
            (fun v => weight v.val) entry ⟨b, block.property.2⟩ q)
          (fun v => if v = p then 1 else 0))).sum := by
  have recurrence := two_root_terminal_endpoint_recurrence vertices weight away
    (fun v => if v = p then 1 else 0)
  have same : terminalPredecessorMass vertices weight a b p =
      ((twoRootTerminalGraphListing vertices a b).elements.map (fun graph =>
        graphMassWeight vertices weight graph.val *
          (if terminalPredecessor vertices graph = p then 1 else 0))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro graph _
    by_cases equal : terminalPredecessor vertices graph = p <;> simp only
      [equal, if_true, if_false, Nat.mul_one, Nat.mul_zero]
  exact same.trans recurrence

theorem terminal_predecessor_equal_marks_zero (vertices : FiniteListing V) (weight : V → Nat)
    (a p : V) : terminalPredecessorMass vertices weight a a p = 0 := by
  have empty : (twoRootTerminalGraphListing vertices a a).elements = [] :=
    List.eq_nil_iff_forall_not_mem.mpr (fun graph _ => graph.property.distinct rfl)
  simp only [terminalPredecessorMass, empty, List.map_nil, List.sum_nil]

end ReducibleFlow.Formal

