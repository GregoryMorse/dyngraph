module
public import TerminalEntryMassEndpointWords

@[expose] public section

/-! The ENTIRE actual terminal branch observation in the numeric profile
coordinates, including the root Counter and subset binomial factors.
The final original graph comparison requires an explicitly proved every-key
child model; this law is then used by strict recursive count induction. -/
namespace ReducibleFlow.Formal

theorem standalone_valid_header_terminal_branch_mass_word_observation (a : Nat) (root : Nat × Int)
    (choice : List Nat × List Nat × Nat) (child : FiniteWeightedTable Nat) (observe : Nat → Nat) :
    weightedTableObservation (standaloneValidHeaderTerminalBranch a root choice child)
      (fun value => (observe value : Int)) =
    (root.snd * (choice.snd.snd : Int)) *
      (((2 ^ a - 1) ^ (choice.snd.fst.length + 1) *
        (choice.snd.fst.map (fun value => 2 ^ value - 1)).prod : Nat) : Int) *
      weightedTableObservation child
        (fun predecessor => (terminalMassWordEndpoint root.fst choice.snd.fst predecessor observe : Int)) := by
  have scale (value : Nat → Int) (factor : Int) :
      weightedTableObservation child (fun p => value p * factor) =
        weightedTableObservation child value * factor := by
    unfold weightedTableObservation
    simp only [← Int.mul_assoc]
    exact sum_map_mul_right_integer child factor (fun row => row.snd * value row.fst)
  have addConstant (constant : Int) (value : Nat → Int) :
      weightedTableObservation child (fun p => constant + value p) =
        constant * weightedTableObservation child (fun _ => 1) + weightedTableObservation child value := by
    unfold weightedTableObservation
    simp only [Int.mul_add, Int.mul_one]
    rw [sum_map_add_integer, sum_map_mul_right_integer child constant Prod.snd]
    rw [Int.mul_comm ((child.map Prod.snd).sum) constant]
  let tail := choice.snd.fst
  let qe := (2 ^ root.fst - 1 : Nat)
  have kernel : weightedTableObservation child
      (fun p => (terminalMassWordEndpoint root.fst tail p observe : Int)) =
      if tail = [] then
        (qe : Int) * weightedTableObservation child (fun _ => 1) * (observe root.fst : Int) +
          weightedTableObservation child (fun p => (2 ^ p - 1 : Nat) * (observe p : Int))
      else
        ((qe : Int) * weightedTableObservation child (fun _ => 1) +
          weightedTableObservation child (fun p => ((2 ^ p - 1 : Nat) : Int))) *
          (Factorial (tail.length - 1) : Int) * (tail.map (fun p => (observe p : Int))).sum := by
    by_cases empty : tail = []
    · simp only [terminalMassWordEndpoint, empty, ite_true, Int.natCast_add, Int.natCast_mul]
      rw [addConstant]
      simp only [qe, Int.mul_assoc, Int.mul_comm]
    · simp only [terminalMassWordEndpoint, empty, ite_false, Int.natCast_mul, Int.natCast_add]
      rw [← sum_map_nat_cast tail observe]
      have same : (fun p => (Factorial (tail.length - 1) : Int) *
          ((((2 ^ root.fst - 1 : Nat) : Int) + ((2 ^ p - 1 : Nat) : Int)) *
            (tail.map (fun p => (observe p : Int))).sum)) =
          (fun p => ((((2 ^ root.fst - 1 : Nat) : Int) + ((2 ^ p - 1 : Nat) : Int)) *
            (Factorial (tail.length - 1) : Int)) * (tail.map (fun p => (observe p : Int))).sum) := by
        funext p
        rw [← Int.mul_assoc, Int.mul_comm (Factorial (tail.length - 1) : Int)]
      rw [same, scale, scale, addConstant]
  rw [standalone_valid_header_terminal_branch_observation]
  dsimp only
  rw [standalone_valid_header_terminal_factor]
  have product : (tail.map (fun mass => (standaloneValidHeaderCapacity mass : Int))).prod =
      (((tail.map (fun mass => (2 ^ mass - 1 : Nat))).prod : Nat) : Int) := by
    simpa only [standaloneValidHeaderCapacity, Nat.one_shiftLeft] using
      product_map_nat_cast tail (fun mass => 2 ^ mass - 1)
  rw [product, kernel]
  simp only [standaloneValidHeaderCapacity, Nat.one_shiftLeft, Int.natCast_mul, tail, qe, Int.mul_assoc]

theorem standalone_valid_header_terminal_original_branch_count {V : Type}
    (vertices : FiniteListing V) (mass : V → Nat) {a b : V}
    (data : TerminalBlockEntryChoice a b) (rootMultiplicity : Int) (subsetMultiplicity : Nat)
    (child : FiniteWeightedTable Nat)
    (model : ∀ p, weightedTableLookup child p =
      (listTerminalPredecessorMassClass (mass data.snd.val.val) (mass b)
        (terminalEntryInnerMassWord vertices mass data) p : Int)) (observe : Nat → Nat) :
    weightedTableObservation (standaloneValidHeaderTerminalBranch (mass a)
      (mass data.snd.val.val, rootMultiplicity)
      (terminalEntryInnerMassWord vertices mass data, terminalEntryTailMassWord vertices mass data, subsetMultiplicity)
      child) (fun value => (observe value : Int)) =
    (rootMultiplicity * (subsetMultiplicity : Int)) *
      (terminalBlockEntryEndpointTerm vertices (fun vertex => 2 ^ mass vertex - 1)
        data.fst data.snd.val (fun vertex => observe (mass vertex)) : Int) := by
  have observed := terminal_inner_profile_table_original_observation vertices mass data child model
    (fun p => (terminalMassWordEndpoint (mass data.snd.val.val)
      (terminalEntryTailMassWord vertices mass data) p observe : Int))
  simp only [← Int.natCast_mul, sum_map_nat_cast] at observed
  have original := congrArg (fun value : Nat => (value : Int))
    (terminal_original_entry_mass_word_graph_sum vertices mass data observe)
  rw [Int.natCast_mul, ← observed] at original
  rw [standalone_valid_header_terminal_branch_mass_word_observation]
  dsimp only
  rw [Int.mul_assoc, ← original]

end ReducibleFlow.Formal

