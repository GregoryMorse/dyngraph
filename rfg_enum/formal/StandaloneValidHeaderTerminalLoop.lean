module
public import StandaloneValidHeaderTerminalFlat

@[expose] public section

/-! Entire actual terminal Counter producer: flat initialization, root
class choice, removal of one entry, complete inner/complement choices,
both exit observations, distinct tail branches and untrimmed return. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderTerminalFactor (initial : Int) (tail : List Nat) : Int :=
  tail.foldl (fun factor mass => factor * (standaloneValidHeaderCapacity mass : Int)) initial

theorem standalone_valid_header_terminal_factor (initial : Int) (tail : List Nat) :
    standaloneValidHeaderTerminalFactor initial tail =
      initial * ((tail.map (fun mass => (standaloneValidHeaderCapacity mass : Int))).prod) := by
  induction tail generalizing initial with
  | nil => simp only [standaloneValidHeaderTerminalFactor, List.foldl_nil,
      List.map_nil, List.prod_nil, Int.mul_one]
  | cons mass tail ih =>
    change standaloneValidHeaderTerminalFactor (initial * (standaloneValidHeaderCapacity mass : Int)) tail = _
    rw [ih, List.map_cons, List.prod_cons, Int.mul_assoc]

def standaloneValidHeaderTerminalBranch (a : Nat) (root : Nat × Int)
    (choice : List Nat × List Nat × Nat) (child : FiniteWeightedTable Nat) : FiniteWeightedTable Nat :=
  let qe := (standaloneValidHeaderCapacity root.fst : Int)
  let tail := choice.snd.fst
  let total := weightedTableObservation child (fun _ => 1)
  let factor := standaloneValidHeaderTerminalFactor
    (root.snd * (choice.snd.snd : Int) * (standaloneValidHeaderCapacity a ^ (tail.length + 1) : Nat)) tail
  if tail = [] then
    [(root.fst, factor * qe * total)] ++
      child.map (fun parent =>
        (parent.fst, factor * (standaloneValidHeaderCapacity parent.fst : Int) * parent.snd))
  else
    let exits := qe * total + weightedTableObservation child
      (fun parent => (standaloneValidHeaderCapacity parent : Int))
    (standaloneValidHeaderMassCounter tail).map (fun parent =>
      (parent.fst, factor * exits * parent.snd * (Factorial (tail.length - 1) : Int)))

def standaloneValidHeaderTerminalEntries (a b : Nat) (ordinary : List Nat)
    (child : Nat → Nat → List Nat → FiniteWeightedTable Nat) : FiniteWeightedTable Nat :=
  standaloneValidHeaderTerminalFlatEntries a b ordinary ++
    (standaloneValidHeaderMassCounter ordinary).flatMap (fun root =>
      (standaloneValidHeaderSubsetPairs (standaloneValidHeaderSubtract ordinary [root.fst])).flatMap
        (fun choice => standaloneValidHeaderTerminalBranch a root choice (child root.fst b choice.fst)))

def standaloneValidHeaderTerminalStep (a b : Nat) (ordinary : List Nat)
    (child : Nat → Nat → List Nat → FiniteWeightedTable Nat) : FiniteWeightedTable Nat :=
  standaloneValidHeaderTerminalCounterReturn (standaloneValidHeaderTerminalEntries a b ordinary child)

theorem standalone_valid_header_terminal_branch_observation (a : Nat) (root : Nat × Int)
    (choice : List Nat × List Nat × Nat) (child : FiniteWeightedTable Nat) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderTerminalBranch a root choice child) observe =
      let tail := choice.snd.fst
      let qe := (standaloneValidHeaderCapacity root.fst : Int)
      let total := weightedTableObservation child (fun _ => 1)
      let factor := standaloneValidHeaderTerminalFactor
        (root.snd * (choice.snd.snd : Int) * (standaloneValidHeaderCapacity a ^ (tail.length + 1) : Nat)) tail
      factor * (if tail = [] then
        qe * total * observe root.fst + weightedTableObservation child
          (fun parent => (standaloneValidHeaderCapacity parent : Int) * observe parent)
        else
          (qe * total + weightedTableObservation child
            (fun parent => (standaloneValidHeaderCapacity parent : Int))) *
            (Factorial (tail.length - 1) : Int) * (tail.map observe).sum) := by
  let tail := choice.snd.fst
  let qe := (standaloneValidHeaderCapacity root.fst : Int)
  let total := weightedTableObservation child (fun _ => 1)
  let factor := standaloneValidHeaderTerminalFactor
    (root.snd * (choice.snd.snd : Int) * (standaloneValidHeaderCapacity a ^ (tail.length + 1) : Nat)) tail
  let exits := qe * total + weightedTableObservation child
    (fun parent => (standaloneValidHeaderCapacity parent : Int))
  change weightedTableObservation (if tail = [] then
    [(root.fst, factor * qe * total)] ++ child.map (fun parent =>
      (parent.fst, factor * (standaloneValidHeaderCapacity parent.fst : Int) * parent.snd))
    else (standaloneValidHeaderMassCounter tail).map (fun parent =>
      (parent.fst, factor * exits * parent.snd * (Factorial (tail.length - 1) : Int)))) observe =
    factor * (if tail = [] then qe * total * observe root.fst +
      weightedTableObservation child (fun parent => (standaloneValidHeaderCapacity parent : Int) * observe parent)
      else exits * (Factorial (tail.length - 1) : Int) * (tail.map observe).sum)
  by_cases empty : tail = []
  · rw [ite_eq_left empty, ite_eq_left empty, weighted_table_observation_append]
    have inner : weightedTableObservation (child.map (fun parent =>
        (parent.fst, factor * (standaloneValidHeaderCapacity parent.fst : Int) * parent.snd))) observe =
        factor * weightedTableObservation child
          (fun parent => (standaloneValidHeaderCapacity parent : Int) * observe parent) := by
      unfold weightedTableObservation
      rw [List.map_map, ← sum_map_mul_left_integer child factor]
      apply congrArg List.sum
      apply List.map_congr_left
      intro parent _
      simp only [Function.comp_def, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [inner]
    simp only [weightedTableObservation, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Int.add_zero, Int.mul_add, Int.mul_assoc]
  · rw [ite_eq_right empty, ite_eq_right empty]
    have rows (table : FiniteWeightedTable Nat) (scale stamp : Int) :
        weightedTableObservation (table.map (fun parent =>
          (parent.fst, scale * parent.snd * stamp))) observe =
        (scale * stamp) * weightedTableObservation table observe := by
      unfold weightedTableObservation
      rw [List.map_map, ← sum_map_mul_left_integer table (scale * stamp)]
      apply congrArg List.sum
      apply List.map_congr_left
      intro parent _
      simp only [Function.comp_def, Int.mul_comm, Int.mul_left_comm]
    rw [rows, standalone_valid_header_mass_counter_observation]
    simp only [Int.mul_assoc]

theorem standalone_valid_header_terminal_step_observation (a b : Nat) (ordinary : List Nat)
    (child : Nat → Nat → List Nat → FiniteWeightedTable Nat) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderTerminalStep a b ordinary child) observe =
      weightedTableObservation (standaloneValidHeaderTerminalFlatEntries a b ordinary) observe +
        ((standaloneValidHeaderMassCounter ordinary).map (fun root =>
          ((standaloneValidHeaderSubsetPairs (standaloneValidHeaderSubtract ordinary [root.fst])).map
            (fun choice => weightedTableObservation
              (standaloneValidHeaderTerminalBranch a root choice (child root.fst b choice.fst)) observe)).sum)).sum := by
  rw [standaloneValidHeaderTerminalStep, standalone_valid_header_terminal_counter_observation,
    standaloneValidHeaderTerminalEntries, weighted_table_observation_append]
  unfold weightedTableObservation
  rw [flat_map_weight_sum_integer]
  apply congrArg (fun value => weightedTableObservation
    (standaloneValidHeaderTerminalFlatEntries a b ordinary) observe + value)
  apply congrArg List.sum
  apply List.map_congr_left
  intro root _
  rw [flat_map_weight_sum_integer]

theorem standalone_valid_header_terminal_child_strict (ordinary : List Nat) (root : Nat × Int)
    (rootMember : root ∈ standaloneValidHeaderMassCounter ordinary)
    (choice : List Nat × List Nat × Nat)
    (choiceMember : choice ∈ standaloneValidHeaderSubsetPairs (standaloneValidHeaderSubtract ordinary [root.fst])) :
    choice.fst.length < ordinary.length := by
  have present := standalone_valid_header_mass_counter_support ordinary root rootMember
  have removed := standalone_valid_header_remove_one_length ordinary root.fst present
  obtain ⟨selected, emitted, same⟩ := List.mem_map.mp choiceMember
  subst choice
  have split := standalone_valid_header_choice_length_split
    (standaloneValidHeaderSubtract ordinary [root.fst]) selected emitted
  have positive := List.length_pos_of_mem present
  change selected.fst.length < ordinary.length
  omega

theorem standalone_valid_header_terminal_step_congr (a b : Nat) (ordinary : List Nat)
    (first second : Nat → Nat → List Nat → FiniteWeightedTable Nat)
    (same : ∀ root ∈ standaloneValidHeaderMassCounter ordinary,
      ∀ choice ∈ standaloneValidHeaderSubsetPairs (standaloneValidHeaderSubtract ordinary [root.fst]),
        first root.fst b choice.fst = second root.fst b choice.fst) :
    standaloneValidHeaderTerminalStep a b ordinary first =
      standaloneValidHeaderTerminalStep a b ordinary second := by
  unfold standaloneValidHeaderTerminalStep standaloneValidHeaderTerminalEntries
  apply congrArg standaloneValidHeaderTerminalCounterReturn
  apply congrArg (List.append (standaloneValidHeaderTerminalFlatEntries a b ordinary))
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro root rootMember
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro choice choiceMember
  rw [same root rootMember choice choiceMember]

end ReducibleFlow.Formal

