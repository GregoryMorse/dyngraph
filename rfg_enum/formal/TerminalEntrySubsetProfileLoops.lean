module
public import StandaloneValidHeaderTerminalBranchCounts
public import RetainedForestSieve

@[expose] public section

/-! The original entry/subset coordinates now supply exactly the source's
root Counter and binomial subset loops, with both numeric profile words.
This conversion includes every physical equal-mass label and both full
selection/complement observations. -/
namespace ReducibleFlow.Formal

universe u

noncomputable def terminalEntrySubsetMassWords {V : Type u} (vertices : FiniteListing V)
    (mass : V → Nat) {a b : V} (data : TerminalEntrySubsetChoice a b) : List Nat × List Nat :=
  let remaining := subtypeListing (ordinaryTwoMarkListing vertices a b) (fun vertex => vertex ≠ data.fst)
  (sortedMassList ((subtypeListing remaining data.snd).elements.map (fun vertex => mass vertex.val.val.val)),
    sortedMassList ((subtypeListing remaining (fun vertex => ¬ data.snd vertex)).elements.map
      (fun vertex => mass vertex.val.val.val)))

theorem terminal_original_entry_subset_mass_words {V : Type u}
    (vertices : FiniteListing V) (mass : V → Nat) {a b : V} (different : a ≠ b)
    (data : TerminalEntrySubsetChoice a b) :
    (terminalEntryInnerMassWord vertices mass (terminalEntrySubsetToBlock different data),
      terminalEntryTailMassWord vertices mass (terminalEntrySubsetToBlock different data)) =
      terminalEntrySubsetMassWords vertices mass data := by
  change terminalEntrySubsetMassWords vertices mass
    (terminalBlockEntryToSubset (terminalEntrySubsetToBlock different data)) = _
  exact congrArg (terminalEntrySubsetMassWords vertices mass)
    (terminal_block_entry_subset_roundtrip different data)

theorem standalone_valid_header_entire_original_profile_loop (weights : List Nat) (a b : Nat)
    (observe : Nat → List Nat → List Nat → Int) :
    ((standaloneValidHeaderMassCounter weights).map (fun root => root.snd *
      ((standaloneValidHeaderSubsetPairs (standaloneValidHeaderSubtract weights [root.fst])).map (fun choice =>
        (choice.snd.snd : Int) * observe root.fst choice.fst choice.snd.fst)).sum)).sum =
    ((terminalEntrySubsetChoiceListing (twoMarkVertices (finListing weights.length))
      (none : Option (Option (Fin weights.length))) (some none)).elements.map (fun data =>
      observe (twoMarkMass a b (fun i => weights[i.val]'i.isLt) data.fst.val)
        (terminalEntrySubsetMassWords (twoMarkVertices (finListing weights.length))
          (twoMarkMass a b (fun i => weights[i.val]'i.isLt)) data).fst
        (terminalEntrySubsetMassWords (twoMarkVertices (finListing weights.length))
          (twoMarkMass a b (fun i => weights[i.val]'i.isLt)) data).snd)).sum := by
  let vertices := twoMarkVertices (finListing weights.length)
  let mass := twoMarkMass a b (fun i : Fin weights.length => weights[i.val]'i.isLt)
  let ordinary := ordinaryTwoMarkListing vertices none (some none)
  let query : Nat → Int := fun root =>
    ((standaloneValidHeaderSubsetPairs (standaloneValidHeaderSubtract weights [root])).map
      (fun choice => (choice.snd.snd : Int) * observe root choice.fst choice.snd.fst)).sum
  change weightedTableObservation (standaloneValidHeaderMassCounter weights) query = _
  rw [standalone_valid_header_mass_counter_observation]
  have relabeled := weighted_sum_relabel_integer ordinary (finListing weights.length)
    (terminalOrdinaryPositionLabels (Fin weights.length))
    (fun entry => query (mass entry.val)) (fun i => query (weights[i.val]'i.isLt))
    (fun entry => congrArg query (terminal_ordinary_position_mass entry a b _))
  have values := congrArg (fun word : List Nat => (word.map query).sum) (indexed_mass_values weights)
  simp only [List.map_map, Function.comp_def] at values
  rw [← values, ← relabeled]
  rw [terminalEntrySubsetChoiceListing, weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  let original := terminalEntrySubsetToBlock (a := (none : Option (Option (Fin weights.length))))
    (b := some none) (by simp) ⟨entry, fun _ => False⟩
  have subsets := standalone_valid_header_actual_remaining_subset_loop weights a b original
    (fun inner tail => observe (mass entry.val) inner tail)
  exact subsets

end ReducibleFlow.Formal

