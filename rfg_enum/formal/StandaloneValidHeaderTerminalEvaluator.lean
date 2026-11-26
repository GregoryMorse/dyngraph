module
public import StandaloneValidHeaderTerminalLoop
import all Init.Data.List.Sort.Basic

@[expose] public section

/-! Actual complete terminal evaluator with a derived sufficient length
bound. Every child loses the chosen entry; all sufficient fuels return
the same ENTIRE table. This establishes the source recursive execution,
distinct from the remaining nonflat graph-count/relabeling bridge. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderTerminalFuel : Nat → Nat → Nat → List Nat → FiniteWeightedTable Nat
  | 0, _, _, _ => []
  | fuel + 1, a, b, ordinary =>
    standaloneValidHeaderTerminalStep a b ordinary (standaloneValidHeaderTerminalFuel fuel)

def standaloneValidHeaderTerminal (a b : Nat) (ordinary : List Nat) : FiniteWeightedTable Nat :=
  standaloneValidHeaderTerminalFuel (ordinary.length + 1) a b ordinary

theorem standalone_valid_header_terminal_fuel_stable (fuel other a b : Nat) (ordinary : List Nat)
    (enough : ordinary.length + 1 ≤ fuel) (otherEnough : ordinary.length + 1 ≤ other) :
    standaloneValidHeaderTerminalFuel fuel a b ordinary =
      standaloneValidHeaderTerminalFuel other a b ordinary := by
  induction fuel generalizing other a b ordinary with
  | zero => omega
  | succ fuel ih =>
    cases other with
    | zero => omega
    | succ other =>
      rw [standaloneValidHeaderTerminalFuel, standaloneValidHeaderTerminalFuel]
      apply standalone_valid_header_terminal_step_congr
      intro root rootMember choice choiceMember
      have smaller := standalone_valid_header_terminal_child_strict ordinary root rootMember choice choiceMember
      apply ih
      · omega
      · omega

theorem standalone_valid_header_terminal_fuel_entire (fuel a b : Nat) (ordinary : List Nat)
    (enough : ordinary.length + 1 ≤ fuel) :
    standaloneValidHeaderTerminalFuel fuel a b ordinary = standaloneValidHeaderTerminal a b ordinary :=
  standalone_valid_header_terminal_fuel_stable fuel (ordinary.length + 1) a b ordinary enough (Nat.le_refl _)

theorem standalone_valid_header_terminal_actual_recursion (a b : Nat) (ordinary : List Nat) :
    standaloneValidHeaderTerminal a b ordinary =
      standaloneValidHeaderTerminalStep a b ordinary standaloneValidHeaderTerminal := by
  unfold standaloneValidHeaderTerminal
  rw [standaloneValidHeaderTerminalFuel]
  apply standalone_valid_header_terminal_step_congr
  intro root rootMember choice choiceMember
  have smaller := standalone_valid_header_terminal_child_strict ordinary root rootMember choice choiceMember
  exact standalone_valid_header_terminal_fuel_entire ordinary.length root.fst b choice.fst (by omega)

theorem standalone_valid_header_terminal_entire_observation (a b : Nat) (ordinary : List Nat)
    (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderTerminal a b ordinary) observe =
      weightedTableObservation (standaloneValidHeaderTerminalFlatEntries a b ordinary) observe +
        ((standaloneValidHeaderMassCounter ordinary).map (fun root =>
          ((standaloneValidHeaderSubsetPairs (standaloneValidHeaderSubtract ordinary [root.fst])).map
            (fun choice => weightedTableObservation (standaloneValidHeaderTerminalBranch a root choice
              (standaloneValidHeaderTerminal root.fst b choice.fst)) observe)).sum)).sum := by
  rw [standalone_valid_header_terminal_actual_recursion]
  exact standalone_valid_header_terminal_step_observation a b ordinary standaloneValidHeaderTerminal observe

theorem standalone_valid_header_terminal_unique (a b : Nat) (ordinary : List Nat) :
    ((standaloneValidHeaderTerminal a b ordinary).map Prod.fst).Nodup :=
  standalone_valid_header_terminal_counter_unique _

theorem standalone_valid_header_terminal_actual_getter (a b : Nat) (ordinary : List Nat) (mass : Nat) :
    standaloneCfgDictionaryRead (standaloneValidHeaderTerminal a b ordinary) mass =
      weightedTableLookup (standaloneValidHeaderTerminalEntries a b ordinary standaloneValidHeaderTerminal) mass := by
  rw [standalone_valid_header_terminal_actual_recursion]
  exact standalone_valid_header_terminal_counter_getter _ mass

theorem standalone_valid_header_terminal_empty (a b : Nat) :
    standaloneValidHeaderTerminal a b [] =
      [(b, ((standaloneValidHeaderCapacity a * standaloneValidHeaderCapacity b : Nat) : Int))] := by
  simp only [standaloneValidHeaderTerminal, List.length_nil, Nat.zero_add,
    standaloneValidHeaderTerminalFuel, standaloneValidHeaderTerminalStep,
    standaloneValidHeaderTerminalEntries, standaloneValidHeaderMassCounter,
    List.map_nil, standaloneValidHeaderCounterLoop, List.foldl_nil, List.flatMap_nil,
    List.append_nil, standaloneValidHeaderTerminalCounterReturn,
    standaloneValidHeaderTerminalFlatEntries, ite_true,
    standaloneValidHeaderTerminalFlatFactor, standaloneValidHeaderFanProduct,
    Nat.pow_one, List.foldl_cons, standaloneCfgDictionaryRead,
    standaloneCfgDictionaryWrite, Int.zero_add, List.mergeSort]

end ReducibleFlow.Formal

