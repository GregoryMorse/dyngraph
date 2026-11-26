module
public import StandaloneValidHeaderTerminalNonflatCounts

@[expose] public section

/-! Derive the child models from genuine strict original-position descent.
The actual complete source recursive evaluator then counts the original
terminal graph family at EVERY predecessor mass key, without a source or
child correctness premise. -/
namespace ReducibleFlow.Formal

theorem standalone_valid_header_original_inner_word_strict (ordinary : List Nat) (a b : Nat)
    (data : TerminalEntrySubsetChoice (none : Option (Option (Fin ordinary.length))) (some none)) :
    (terminalEntrySubsetMassWords (twoMarkVertices (finListing ordinary.length))
      (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt)) data).fst.length < ordinary.length := by
  let vertices := twoMarkVertices (finListing ordinary.length)
  let marked := ordinaryTwoMarkListing vertices none (some none)
  let remaining := subtypeListing marked (fun vertex => vertex ≠ data.fst)
  have labels := terminalOrdinaryPositionLabels (Fin ordinary.length)
  have size := bijection_listing_length marked (finListing ordinary.length)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [fin_listing_length] at size
  have split := split_root_complement_size marked data.fst
  have positive := List.length_pos_of_mem (marked.complete data.fst)
  have subsets := subset_and_complement_size remaining data.snd
  dsimp only [terminalEntrySubsetMassWords]
  rw [sorted_mass_list_length, List.length_map]
  change (subtypeListing remaining data.snd).elements.length < ordinary.length
  change remaining.elements.length = marked.elements.length - 1 at split
  omega

theorem standalone_valid_header_terminal_native_every_key (a b : Nat) (ordinary : List Nat) (p : Nat) :
    weightedTableLookup (standaloneValidHeaderTerminal a b ordinary) p =
      (listTerminalPredecessorMassClass a b ordinary p : Int) := by
  have all : ∀ size, ∀ a b ordinary, ordinary.length = size → ∀ p,
      weightedTableLookup (standaloneValidHeaderTerminal a b ordinary) p =
        (listTerminalPredecessorMassClass a b ordinary p : Int) := by
    intro size
    induction size using Nat.strongRecOn with
    | ind size ih =>
      intro a b ordinary length p
      have model : ∀ data : TerminalEntrySubsetChoice (none : Option (Option (Fin ordinary.length))) (some none), ∀ q,
          weightedTableLookup (standaloneValidHeaderTerminal
            (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt) data.fst.val) b
            (terminalEntrySubsetMassWords (twoMarkVertices (finListing ordinary.length))
              (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt)) data).fst) q =
          (listTerminalPredecessorMassClass (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt) data.fst.val) b
            (terminalEntrySubsetMassWords (twoMarkVertices (finListing ordinary.length))
              (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt)) data).fst q : Int) := by
        intro data q
        apply ih _
          (by rw [← length]; exact standalone_valid_header_original_inner_word_strict ordinary a b data)
          _ _ _ rfl q
      rw [standalone_valid_header_terminal_actual_recursion]
      have counted := standalone_valid_header_terminal_step_original_count a b ordinary
        standaloneValidHeaderTerminal model (fun value => if value = p then 1 else 0)
      have indicator : (fun value => ((if value = p then 1 else 0 : Nat) : Int)) =
          (fun value => if value = p then (1 : Int) else 0) := by
        funext value
        by_cases same : value = p <;> simp only [same, ite_true, ite_false, Int.natCast_one, Int.natCast_zero]
      rw [indicator] at counted
      have graphTerms :
          ((twoRootTerminalGraphListing (twoMarkVertices (finListing ordinary.length)) none (some none)).elements.map
            (fun graph => graphMassWeight (twoMarkVertices (finListing ordinary.length))
              (fun vertex => 2 ^ twoMarkMass a b (fun i => ordinary[i.val]'i.isLt) vertex - 1) graph.val *
              (if twoMarkMass a b (fun i => ordinary[i.val]'i.isLt)
                (terminalPredecessor (twoMarkVertices (finListing ordinary.length)) graph) = p then 1 else 0))).sum =
            listTerminalPredecessorMassClass a b ordinary p := by
        unfold listTerminalPredecessorMassClass terminalPredecessorMassClass
        apply congrArg List.sum
        apply List.map_congr_left
        intro graph _
        by_cases same : twoMarkMass a b (fun i => ordinary[i.val]'i.isLt)
            (terminalPredecessor (twoMarkVertices (finListing ordinary.length)) graph) = p <;>
          simp only [same, ite_true, ite_false, Nat.mul_one, Nat.mul_zero]
      rw [graphTerms] at counted
      exact counted
  exact all ordinary.length a b ordinary rfl p

theorem standalone_valid_header_terminal_native_class_compiler (a b : Nat) (ordinary : List Nat) (p : Nat) :
    weightedTableLookup (standaloneValidHeaderTerminal a b ordinary) p =
      (listTerminalMassClassCompiler a b ordinary p : Int) := by
  rw [list_terminal_mass_class_compiler_exact]
  exact standalone_valid_header_terminal_native_every_key a b ordinary p

theorem standalone_valid_header_terminal_native_getter (a b : Nat) (ordinary : List Nat) (p : Nat) :
    standaloneCfgDictionaryRead (standaloneValidHeaderTerminal a b ordinary) p =
      (listTerminalPredecessorMassClass a b ordinary p : Int) := by
  rw [standalone_cfg_dictionary_read_whole_lookup _ (standalone_valid_header_terminal_unique a b ordinary)]
  exact standalone_valid_header_terminal_native_every_key a b ordinary p

theorem standalone_valid_header_terminal_native_original_observation (a b : Nat) (ordinary : List Nat)
    (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderTerminal a b ordinary) observe =
      ((twoRootTerminalGraphListing (twoMarkVertices (finListing ordinary.length)) none (some none)).elements.map
        (fun graph => (graphMassWeight (twoMarkVertices (finListing ordinary.length))
          (fun vertex => 2 ^ twoMarkMass a b (fun i => ordinary[i.val]'i.isLt) vertex - 1) graph.val : Int) *
          observe (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt)
            (terminalPredecessor (twoMarkVertices (finListing ordinary.length)) graph)))).sum := by
  apply terminal_every_key_table_original_observation
  exact standalone_valid_header_terminal_native_every_key a b ordinary

theorem standalone_valid_header_terminal_native_values_total (a b : Nat) (ordinary : List Nat) :
    ((standaloneValidHeaderTerminal a b ordinary).map Prod.snd).sum =
      (listTwoRootTerminalMass a b ordinary : Int) := by
  have total := standalone_valid_header_terminal_native_original_observation a b ordinary (fun _ => 1)
  simp only [weightedTableObservation, Int.mul_one, sum_map_nat_cast] at total
  exact total

theorem standalone_valid_header_terminal_native_total_compiler (a b : Nat) (ordinary : List Nat) :
    ((standaloneValidHeaderTerminal a b ordinary).map Prod.snd).sum =
      (listTerminalMassCompiler a b ordinary : Int) := by
  rw [list_terminal_mass_compiler_exact]
  exact standalone_valid_header_terminal_native_values_total a b ordinary

end ReducibleFlow.Formal

