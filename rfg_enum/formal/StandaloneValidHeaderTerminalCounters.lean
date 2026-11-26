module
public import StandaloneValidHeaderTwoAssemblies

@[expose] public section

/-! Counter(ordinary).items() is in first-insertion order. In contrast
to the assembly tables, the terminal return sorts ALL Counter items and
does not trim zeros. Both source operations are retained here. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderMassCounter (weights : List Nat) : FiniteWeightedTable Nat :=
  standaloneValidHeaderCounterLoop (weights.map (fun mass => (mass, 1))) []

theorem standalone_valid_header_mass_counter_observation (weights : List Nat)
    (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderMassCounter weights) observe =
      (weights.map observe).sum := by
  rw [standaloneValidHeaderMassCounter, standalone_valid_header_counter_loop_observation]
  simp only [weightedTableObservation, List.map_nil, List.sum_nil, Int.zero_add,
    List.map_map, Function.comp_def, Int.one_mul]

theorem standalone_valid_header_mass_counter_unique (weights : List Nat) :
    ((standaloneValidHeaderMassCounter weights).map Prod.fst).Nodup :=
  standalone_valid_header_counter_loop_unique _ [] List.nodup_nil

theorem standalone_valid_header_counter_loop_key_property (entries table : FiniteWeightedTable Nat)
    (property : Nat → Prop) (added : ∀ entry ∈ entries, property entry.fst)
    (before : ∀ entry ∈ table, property entry.fst) :
    ∀ entry ∈ standaloneValidHeaderCounterLoop entries table, property entry.fst := by
  induction entries generalizing table with
  | nil => exact before
  | cons head tail ih =>
    change ∀ entry ∈ standaloneValidHeaderCounterLoop tail
      (standaloneCfgDictionaryWrite (head.fst, standaloneCfgDictionaryRead table head.fst + head.snd) table), _
    apply ih
    · intro entry member
      exact added entry (List.mem_cons.mpr (Or.inr member))
    · rw [standalone_cfg_dictionary_assignment_as_increment]
      exact weighted_table_insert_preserves_key_property head table property
        (added head List.mem_cons_self) before

theorem standalone_valid_header_mass_counter_support (weights : List Nat) (entry : Nat × Int)
    (member : entry ∈ standaloneValidHeaderMassCounter weights) : entry.fst ∈ weights := by
  apply standalone_valid_header_counter_loop_key_property
    (weights.map (fun mass => (mass, 1))) [] (fun mass => mass ∈ weights) _ _ entry member
  · intro emitted inside
    obtain ⟨mass, present, same⟩ := List.mem_map.mp inside
    subst emitted
    exact present
  · intro emitted inside
    cases inside

theorem standalone_valid_header_mass_counter_getter (weights : List Nat) (mass : Nat) :
    standaloneCfgDictionaryRead (standaloneValidHeaderMassCounter weights) mass =
      (weights.count mass : Int) := by
  rw [standalone_cfg_dictionary_read_whole_lookup _ (standalone_valid_header_mass_counter_unique weights),
    weightedTableLookup, standalone_valid_header_mass_counter_observation]
  have counted := list_count_map_nat_indicator weights id mass
  simp only [List.map_id, id_eq] at counted
  rw [counted, ← sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro value _
  by_cases same : value = mass <;> simp only [same, ite_true, ite_false, Int.natCast_one, Int.natCast_zero]

theorem standalone_valid_header_mass_counter_entry_count (weights : List Nat) (entry : Nat × Int)
    (member : entry ∈ standaloneValidHeaderMassCounter weights) :
    entry.snd = (weights.count entry.fst : Int) := by
  have actual := standalone_valid_header_dictionary_member _
    (standalone_valid_header_mass_counter_unique weights) entry member
  rw [standalone_valid_header_mass_counter_getter] at actual
  exact actual.symm

def standaloneValidHeaderTerminalCounterReturn (entries : FiniteWeightedTable Nat) :
    FiniteWeightedTable Nat :=
  (standaloneValidHeaderCounterLoop entries []).mergeSort (fun a b => decide (a.fst ≤ b.fst))

theorem standalone_valid_header_terminal_counter_observation (entries : FiniteWeightedTable Nat)
    (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderTerminalCounterReturn entries) observe =
      weightedTableObservation entries observe := by
  unfold standaloneValidHeaderTerminalCounterReturn weightedTableObservation
  rw [permutation_sum_integer ((List.mergeSort_perm _ _).map _)]
  change weightedTableObservation (standaloneValidHeaderCounterLoop entries []) observe = _
  rw [standalone_valid_header_counter_loop_observation]
  simp only [weightedTableObservation, List.map_nil, List.sum_nil, Int.zero_add]

theorem standalone_valid_header_terminal_counter_unique (entries : FiniteWeightedTable Nat) :
    ((standaloneValidHeaderTerminalCounterReturn entries).map Prod.fst).Nodup :=
  ((List.mergeSort_perm _ _).map Prod.fst).symm.nodup
    (standalone_valid_header_counter_loop_unique entries [] List.nodup_nil)

theorem standalone_valid_header_terminal_counter_getter (entries : FiniteWeightedTable Nat) (mass : Nat) :
    standaloneCfgDictionaryRead (standaloneValidHeaderTerminalCounterReturn entries) mass =
      weightedTableLookup entries mass := by
  rw [standalone_cfg_dictionary_read_whole_lookup _
    (standalone_valid_header_terminal_counter_unique entries), weightedTableLookup,
    standalone_valid_header_terminal_counter_observation]
  rfl

theorem standalone_valid_header_remove_one_length (weights : List Nat) (entry : Nat)
    (present : entry ∈ weights) :
    (standaloneValidHeaderSubtract weights [entry]).length = weights.length - 1 := by
  have counts : (standaloneValidHeaderSubtract weights [entry]).Perm (weights.erase entry) := by
    apply List.perm_iff_count.mpr
    intro mass
    rw [standalone_valid_header_subtract_exact]
    change (standaloneUnlabeledMsSub weights [entry]).count mass = _
    rw [standalone_unlabeled_ms_sub_count, List.count_erase]
    simp only [List.count_cons, List.count_nil, Nat.zero_add]
  exact counts.length_eq.trans (List.length_erase_of_mem present)

end ReducibleFlow.Formal

