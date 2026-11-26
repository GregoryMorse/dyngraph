module
public import TerminalNonflatEntrySubsetCounts

@[expose] public section

/-! Evaluate the ORIGINAL exterior Hamiltonian endpoint factor at a
chosen inner entry/predecessor. Its two cases are exactly the terminal
source's empty-tail and nonempty-tail exit updates. -/
namespace ReducibleFlow.Formal

variable {V : Type}

theorem terminal_entry_outer_endpoint_value (vertices : FiniteListing V) (weight : V → Nat)
    {a b : V} (block : TerminalBlock V a b) (entry predecessor : BlockLabel block)
    (observe : V → Nat) :
    let outside := complementListing vertices block
    let first : ComplementLabel block := ⟨a, block.property.1⟩
    let outer := subtypeListing (optionVertexListing outside) (fun vertex => vertex ≠ some first)
    let root : {vertex : Option (ComplementLabel block) // vertex ≠ some first} := ⟨none, by simp⟩
    let tail := subtypeListing outside (fun vertex => vertex ≠ first)
    wordEndpointSum
      (@List.erase _ (@instBEqOfDecidableEq _ (Classical.typeDecidableEq _)) outer.elements root)
      root (fun endpoint =>
        weight entry.val * observe (predicateMerge (terminalSourcePort entry endpoint.val)) +
        weight predecessor.val * observe (predicateMerge (terminalSourcePort predecessor endpoint.val))) =
      if tail.elements = [] then
        weight entry.val * observe entry.val + weight predecessor.val * observe predecessor.val
      else Factorial (tail.elements.length - 1) *
        ((weight entry.val + weight predecessor.val) * (tail.elements.map (fun vertex => observe vertex.val.val)).sum) := by
  classical
  dsimp only
  let outside := complementListing vertices block
  let first : ComplementLabel block := ⟨a, block.property.1⟩
  let outer := subtypeListing (optionVertexListing outside) (fun vertex => vertex ≠ some first)
  let root : {vertex : Option (ComplementLabel block) // vertex ≠ some first} := ⟨none, by simp⟩
  let tail := subtypeListing outside (fun vertex => vertex ≠ first)
  let labels := outerRootComplementLabels first
  let right : Option {vertex : ComplementLabel block // vertex ≠ first} → Nat := fun endpoint =>
    match endpoint with
    | none => weight entry.val * observe entry.val + weight predecessor.val * observe predecessor.val
    | some vertex => (weight entry.val + weight predecessor.val) * observe vertex.val.val
  have mapped := @standalone_valid_header_endpoint_relabel _ _
    (Classical.typeDecidableEq _) (Classical.typeDecidableEq _)
    outer (protectedBlockVertices tail) labels root
    (fun endpoint =>
      weight entry.val * observe (predicateMerge (terminalSourcePort entry endpoint.val)) +
      weight predecessor.val * observe (predicateMerge (terminalSourcePort predecessor endpoint.val))) right (by
        intro endpoint
        rcases endpoint with ⟨endpoint, different⟩
        cases endpoint with
        | none => rfl
        | some vertex =>
          change weight entry.val * observe vertex.val + weight predecessor.val * observe vertex.val =
            (weight entry.val + weight predecessor.val) * observe vertex.val
          exact (Nat.add_mul _ _ _).symm)
  rw [mapped]
  simp only [protectedBlockVertices, labels, outerRootComplementLabels, root,
    List.erase_cons_head, wordEndpointSum, List.length_map, List.map_map,
    Function.comp_def, right]
  have empty : tail.elements.map some = [] ↔ tail.elements = [] := List.map_eq_nil_iff
  simp only [empty]
  by_cases zero : tail.elements = []
  · rw [ite_eq_left zero, ite_eq_left zero]
  · rw [ite_eq_right zero, ite_eq_right zero, sum_map_mul_left_nat]

theorem terminal_block_entry_endpoint_evaluation (vertices : FiniteListing V) (weight : V → Nat)
    {a b : V} (block : TerminalBlock V a b) (entry : BlockLabel block) (observe : V → Nat) :
    terminalBlockEntryEndpointTerm vertices weight block entry observe =
      let inside := blockListing vertices block
      let outside := complementListing vertices block
      let first : ComplementLabel block := ⟨a, block.property.1⟩
      let tail := subtypeListing outside (fun vertex => vertex ≠ first)
      terminalExteriorMass outside (fun vertex => weight vertex.val) first *
        ((inside.elements.map (fun predecessor =>
          terminalPredecessorMass inside (fun vertex => weight vertex.val)
            entry ⟨b, block.property.2⟩ predecessor *
          (if tail.elements = [] then
            weight entry.val * observe entry.val + weight predecessor.val * observe predecessor.val
            else Factorial (tail.elements.length - 1) *
              ((weight entry.val + weight predecessor.val) *
                (tail.elements.map (fun vertex => observe vertex.val.val)).sum)))).sum) := by
  dsimp only
  unfold terminalBlockEntryEndpointTerm
  apply congrArg (fun value => terminalExteriorMass (complementListing vertices block)
    (fun vertex => weight vertex.val) ⟨a, block.property.1⟩ * value)
  apply congrArg List.sum
  apply List.map_congr_left
  intro predecessor _
  rw [terminal_entry_outer_endpoint_value vertices weight block entry predecessor observe]

end ReducibleFlow.Formal

