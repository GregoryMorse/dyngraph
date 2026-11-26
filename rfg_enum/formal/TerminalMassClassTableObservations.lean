module
public import TerminalEntryProfileCounts
public import FiniteWeightedObservationExt

@[expose] public section

/-! A graph-list table is solely a finite proof witness for original
cardinality. Every-key native class counts determine every finite signed
observation consumed by the ACTUAL source; no truncated support or
assumed production graph enumeration is used. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def terminalOriginalMassWitness (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) : FiniteWeightedTable Nat :=
  (twoRootTerminalGraphListing vertices a b).elements.map (fun graph =>
    (mass (terminalPredecessor vertices graph),
      (graphMassWeight vertices (fun vertex => 2 ^ mass vertex - 1) graph.val : Int)))

theorem terminal_original_mass_witness_every_key (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (p : Nat) :
    weightedTableLookup (terminalOriginalMassWitness vertices mass a b) p =
      (terminalPredecessorMassClass vertices mass a b p : Int) := by
  unfold weightedTableLookup weightedTableObservation terminalOriginalMassWitness terminalPredecessorMassClass
  rw [List.map_map, ← sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  dsimp only [Function.comp_def]
  by_cases same : mass (terminalPredecessor vertices graph) = p
  · simp only [same, ite_true, Int.mul_one]
  · simp only [same, ite_false, Int.mul_zero, Int.natCast_zero]

theorem terminal_original_mass_witness_observation (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (observe : Nat → Int) :
    weightedTableObservation (terminalOriginalMassWitness vertices mass a b) observe =
      ((twoRootTerminalGraphListing vertices a b).elements.map (fun graph =>
        (graphMassWeight vertices (fun vertex => 2 ^ mass vertex - 1) graph.val : Int) *
          observe (mass (terminalPredecessor vertices graph)))).sum := by
  unfold weightedTableObservation terminalOriginalMassWitness
  rw [List.map_map]
  rfl

theorem terminal_every_key_table_original_observation (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (table : FiniteWeightedTable Nat)
    (model : ∀ p, weightedTableLookup table p = (terminalPredecessorMassClass vertices mass a b p : Int))
    (observe : Nat → Int) :
    weightedTableObservation table observe =
      ((twoRootTerminalGraphListing vertices a b).elements.map (fun graph =>
        (graphMassWeight vertices (fun vertex => 2 ^ mass vertex - 1) graph.val : Int) *
          observe (mass (terminalPredecessor vertices graph)))).sum := by
  have transferred := weighted_table_lookup_observation_ext table
    (terminalOriginalMassWitness vertices mass a b)
    (fun p => (model p).trans (terminal_original_mass_witness_every_key vertices mass a b p).symm) observe
  exact transferred.trans (terminal_original_mass_witness_observation vertices mass a b observe)

theorem terminal_inner_profile_table_original_observation (vertices : FiniteListing V) (mass : V → Nat)
    {a b : V} (data : TerminalBlockEntryChoice a b) (table : FiniteWeightedTable Nat)
    (model : ∀ p, weightedTableLookup table p =
      (listTerminalPredecessorMassClass (mass data.snd.val.val) (mass b)
        (terminalEntryInnerMassWord vertices mass data) p : Int)) (observe : Nat → Int) :
    weightedTableObservation table observe =
      ((twoRootTerminalGraphListing (blockListing vertices data.fst)
        data.snd.val ⟨b, data.fst.property.2⟩).elements.map (fun graph =>
          (graphMassWeight (blockListing vertices data.fst)
            (fun vertex => 2 ^ mass vertex.val - 1) graph.val : Int) *
          observe (mass (terminalPredecessor (blockListing vertices data.fst) graph).val))).sum := by
  apply terminal_every_key_table_original_observation
  intro p
  rw [model p, terminal_entry_inner_original_class_count]

end ReducibleFlow.Formal

