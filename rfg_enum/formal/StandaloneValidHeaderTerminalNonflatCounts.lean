module
public import TerminalEntrySubsetProfileLoops

@[expose] public section

/-! ENTIRE actual source nonflat terminal contribution equals the WHOLE
original labeled nonflat graph count. Recursive child class models are
explicit premises on exactly the original entry/subset requests; the final
unconditional evaluator count must derive them by strict recursion. -/
namespace ReducibleFlow.Formal

theorem standalone_valid_header_terminal_nonflat_original_count (a b : Nat) (ordinary : List Nat)
    (child : Nat → Nat → List Nat → FiniteWeightedTable Nat)
    (model : ∀ data : TerminalEntrySubsetChoice (none : Option (Option (Fin ordinary.length))) (some none), ∀ p,
      weightedTableLookup (child (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt) data.fst.val) b
        (terminalEntrySubsetMassWords (twoMarkVertices (finListing ordinary.length))
          (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt)) data).fst) p =
      (listTerminalPredecessorMassClass (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt) data.fst.val) b
        (terminalEntrySubsetMassWords (twoMarkVertices (finListing ordinary.length))
          (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt)) data).fst p : Int)) (observe : Nat → Nat) :
    ((standaloneValidHeaderMassCounter ordinary).map (fun root =>
      ((standaloneValidHeaderSubsetPairs (standaloneValidHeaderSubtract ordinary [root.fst])).map (fun choice =>
        weightedTableObservation (standaloneValidHeaderTerminalBranch a root choice (child root.fst b choice.fst))
          (fun value => (observe value : Int)))).sum)).sum =
    (((nonflatTerminalGraphListing (twoMarkVertices (finListing ordinary.length)) none (some none)).elements.map
      (fun graph => graphMassWeight (twoMarkVertices (finListing ordinary.length))
        (fun vertex => 2 ^ twoMarkMass a b (fun i => ordinary[i.val]'i.isLt) vertex - 1) graph.val *
        observe (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt)
          (terminalPredecessor (twoMarkVertices (finListing ordinary.length)) ⟨graph.val, graph.property.1⟩)))).sum : Int) := by
  let vertices := twoMarkVertices (finListing ordinary.length)
  let mass := twoMarkMass a b (fun i : Fin ordinary.length => ordinary[i.val]'i.isLt)
  let kernel : Nat → List Nat → List Nat → Int := fun entry inner tail =>
    (((2 ^ a - 1) ^ (tail.length + 1) * (tail.map (fun value => 2 ^ value - 1)).prod : Nat) : Int) *
      weightedTableObservation (child entry b inner) (fun p => (terminalMassWordEndpoint entry tail p observe : Int))
  have row (root : Nat × Int) :
      ((standaloneValidHeaderSubsetPairs (standaloneValidHeaderSubtract ordinary [root.fst])).map (fun choice =>
        weightedTableObservation (standaloneValidHeaderTerminalBranch a root choice (child root.fst b choice.fst))
          (fun value => (observe value : Int)))).sum =
      root.snd * ((standaloneValidHeaderSubsetPairs (standaloneValidHeaderSubtract ordinary [root.fst])).map
        (fun choice => (choice.snd.snd : Int) * kernel root.fst choice.fst choice.snd.fst)).sum := by
    rw [← sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro choice _
    rw [standalone_valid_header_terminal_branch_mass_word_observation]
    simp only [kernel, Int.mul_assoc]
  have changed := congrArg List.sum (List.map_congr_left (l := standaloneValidHeaderMassCounter ordinary)
    (fun root _ => row root))
  rw [changed, standalone_valid_header_entire_original_profile_loop ordinary a b kernel]
  have original := terminal_nonflat_original_entry_subset_sum vertices (fun vertex => 2 ^ mass vertex - 1)
    none (some none) (by simp) (fun vertex => observe (mass vertex))
  rw [original, ← sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro data _
  let block := terminalEntrySubsetToBlock (a := (none : Option (Option (Fin ordinary.length))))
    (b := some none) (by simp) data
  have words := terminal_original_entry_subset_mass_words vertices mass (a := none) (b := some none) (by simp) data
  have inner := congrArg Prod.fst words
  have tail := congrArg Prod.snd words
  change terminalEntryInnerMassWord vertices mass block = (terminalEntrySubsetMassWords vertices mass data).fst at inner
  change terminalEntryTailMassWord vertices mass block = (terminalEntrySubsetMassWords vertices mass data).snd at tail
  let table := child (mass data.fst.val) b (terminalEntrySubsetMassWords vertices mass data).fst
  have childModel : ∀ p, weightedTableLookup table p =
      (listTerminalPredecessorMassClass (mass block.snd.val.val) (mass (some none))
        (terminalEntryInnerMassWord vertices mass block) p : Int) := by
    intro p
    rw [inner]
    exact model data p
  have branch := standalone_valid_header_terminal_original_branch_count vertices mass block 1 1 table childModel observe
  rw [standalone_valid_header_terminal_branch_mass_word_observation] at branch
  simp only [Int.natCast_one, Int.one_mul] at branch
  rw [tail] at branch
  exact branch

theorem standalone_valid_header_terminal_step_original_count (a b : Nat) (ordinary : List Nat)
    (child : Nat → Nat → List Nat → FiniteWeightedTable Nat)
    (model : ∀ data : TerminalEntrySubsetChoice (none : Option (Option (Fin ordinary.length))) (some none), ∀ p,
      weightedTableLookup (child (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt) data.fst.val) b
        (terminalEntrySubsetMassWords (twoMarkVertices (finListing ordinary.length))
          (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt)) data).fst) p =
      (listTerminalPredecessorMassClass (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt) data.fst.val) b
        (terminalEntrySubsetMassWords (twoMarkVertices (finListing ordinary.length))
          (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt)) data).fst p : Int)) (observe : Nat → Nat) :
    weightedTableObservation (standaloneValidHeaderTerminalStep a b ordinary child)
      (fun value => (observe value : Int)) =
    (((twoRootTerminalGraphListing (twoMarkVertices (finListing ordinary.length)) none (some none)).elements.map
      (fun graph => graphMassWeight (twoMarkVertices (finListing ordinary.length))
        (fun vertex => 2 ^ twoMarkMass a b (fun i => ordinary[i.val]'i.isLt) vertex - 1) graph.val *
        observe (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt)
          (terminalPredecessor (twoMarkVertices (finListing ordinary.length)) graph)))).sum : Int) := by
  rw [standalone_valid_header_terminal_step_observation,
    standalone_valid_header_terminal_flat_graph_observation,
    standalone_valid_header_terminal_nonflat_original_count a b ordinary child model observe,
    terminal_graph_observed_flat_nonflat (twoMarkVertices (finListing ordinary.length))
      (fun vertex => 2 ^ twoMarkMass a b (fun i => ordinary[i.val]'i.isLt) vertex - 1)
      none (some none) (fun vertex => observe (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt) vertex)),
    Int.natCast_add]

end ReducibleFlow.Formal

