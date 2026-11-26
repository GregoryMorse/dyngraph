module
public import StandaloneLabeledCfgG3Counts

@[expose] public section

/-! Actual G3 nested capacity/row dictionary: each new capacity initializes
its zero row to EMPTY, then writes increasing positive rows. All earlier
direct reads and exact original (vertices,capacity) key orientation. -/
namespace ReducibleFlow.Formal

def standaloneCfgG3Initial : StandaloneCfgG2Storage :=
  fun row => if row = 0 then some [] else none

def standaloneCfgG3StoreStep (bound capacity : Nat) (stored : StandaloneCfgG2Storage) (vertices : Nat) : StandaloneCfgG2Storage :=
  let out := standaloneCfgG3Row bound capacity vertices (fun row => (stored row).getD [])
  fun row => if row = vertices then some out else stored row

def standaloneCfgG3Cache (bound capacity : Nat) : Nat → StandaloneCfgG2Storage
  | 0 => standaloneCfgG3Initial
  | steps + 1 => standaloneCfgG3StoreStep bound capacity (standaloneCfgG3Cache bound capacity steps) (steps + 1)

def standaloneCfgG3CapacityProgram (bound capacity : Nat) : StandaloneCfgG2Storage :=
  (List.range' 1 (bound - capacity)).foldl (standaloneCfgG3StoreStep bound capacity) standaloneCfgG3Initial

theorem standalone_cfg_g3_store_written_row (bound capacity vertices : Nat) (stored : StandaloneCfgG2Storage) :
    standaloneCfgG3StoreStep bound capacity stored vertices vertices =
      some (standaloneCfgG3Row bound capacity vertices (fun row => (stored row).getD [])) := by
  simp only [standaloneCfgG3StoreStep, ite_true]

theorem standalone_cfg_g3_store_other_row (bound capacity vertices row : Nat)
    (stored : StandaloneCfgG2Storage) (other : row ≠ vertices) :
    standaloneCfgG3StoreStep bound capacity stored vertices row = stored row := by
  simp only [standaloneCfgG3StoreStep, ite_eq_right other]

theorem standalone_cfg_g3_cache_actual_schedule (bound capacity steps : Nat) :
    standaloneCfgG3Cache bound capacity steps =
      (List.range' 1 steps).foldl (standaloneCfgG3StoreStep bound capacity) standaloneCfgG3Initial := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    rw [List.range'_1_concat, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, standaloneCfgG3Cache, ih, Nat.add_comm 1 steps]

theorem standalone_cfg_g3_capacity_actual_schedule (bound capacity : Nat) :
    standaloneCfgG3CapacityProgram bound capacity = standaloneCfgG3Cache bound capacity (bound - capacity) :=
  (standalone_cfg_g3_cache_actual_schedule bound capacity (bound - capacity)).symm

theorem standalone_cfg_g3_cache_exact_written_rows (bound capacity steps row : Nat) :
    (standaloneCfgG3Cache bound capacity steps row).isSome = decide (row ≤ steps) := by
  induction steps with
  | zero =>
    unfold standaloneCfgG3Cache standaloneCfgG3Initial
    by_cases empty : row = 0
    · subst row; rfl
    · rw [ite_eq_right empty, Option.isSome_none, decide_eq_false (by omega : ¬ row ≤ 0)]
  | succ steps ih =>
    rw [standaloneCfgG3Cache]
    by_cases new : row = steps + 1
    · subst row
      rw [standalone_cfg_g3_store_written_row, Option.isSome_some, decide_eq_true (Nat.le_refl _)]
    · rw [standalone_cfg_g3_store_other_row bound capacity (steps + 1) row _ new, ih]
      by_cases within : row ≤ steps
      · rw [decide_eq_true within, decide_eq_true (by omega : row ≤ steps + 1)]
      · rw [decide_eq_false within, decide_eq_false (by omega : ¬ row ≤ steps + 1)]

theorem standalone_cfg_g3_every_earlier_direct_read_present (bound capacity steps s : Nat)
    (earlier : s < steps + 1) : ∃ table, standaloneCfgG3Cache bound capacity steps s = some table := by
  have present := standalone_cfg_g3_cache_exact_written_rows bound capacity steps s
  rw [decide_eq_true (by omega : s ≤ steps)] at present
  cases stored : standaloneCfgG3Cache bound capacity steps s with
  | none => rw [stored] at present; contradiction
  | some table => exact ⟨table, rfl⟩

theorem standalone_cfg_g3_cache_empty_zero_row (bound capacity steps : Nat) :
    standaloneCfgG3Cache bound capacity steps 0 = some [] := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    rw [standaloneCfgG3Cache, standalone_cfg_g3_store_other_row bound capacity (steps + 1) 0 _ (by omega), ih]

theorem standalone_cfg_g3_cache_full_support (bound capacity steps row : Nat) :
    ∀ cell ∈ (standaloneCfgG3Cache bound capacity steps row).getD [], cell.fst ≤ row := by
  induction steps generalizing row with
  | zero =>
    unfold standaloneCfgG3Cache standaloneCfgG3Initial
    by_cases empty : row = 0
    · rw [ite_eq_left empty]; intro cell member; cases member
    · rw [ite_eq_right empty]; intro cell member; cases member
  | succ steps ih =>
    rw [standaloneCfgG3Cache]
    by_cases new : row = steps + 1
    · subst row
      rw [standalone_cfg_g3_store_written_row]
      intro cell member
      exact (standalone_cfg_g3_row_full_support bound capacity (steps + 1) _
        (fun s _ _ => ih s) cell member).2
    · rw [standalone_cfg_g3_store_other_row bound capacity (steps + 1) row _ new]
      exact ih row

theorem standalone_cfg_g3_cache_dictionary_unique (bound capacity steps row : Nat)
    (table : StandaloneCfgBlockDictionary) (stored : standaloneCfgG3Cache bound capacity steps row = some table) :
    (table.map Prod.fst).Nodup := by
  induction steps with
  | zero =>
    unfold standaloneCfgG3Cache standaloneCfgG3Initial at stored
    by_cases empty : row = 0
    · rw [ite_eq_left empty] at stored
      cases Option.some.inj stored
      exact List.nodup_nil
    · rw [ite_eq_right empty] at stored; contradiction
  | succ steps ih =>
    rw [standaloneCfgG3Cache] at stored
    by_cases new : row = steps + 1
    · subst row
      rw [standalone_cfg_g3_store_written_row] at stored
      cases Option.some.inj stored
      exact standalone_cfg_g3_entire_row_unique _ _ _ _
    · rw [standalone_cfg_g3_store_other_row bound capacity (steps + 1) row _ new] at stored
      exact ih stored

theorem standalone_cfg_g3_actual_cache_whole_count (bound capacity steps row key : Nat)
    (positive : 0 < capacity) (frame : steps + capacity ≤ bound) (written : row ≤ steps) :
    weightedTableLookup ((standaloneCfgG3Cache bound capacity steps row).getD []) key =
      (RegionCoReachPointedAssemblyNumber capacity row key : Int) := by
  induction steps generalizing row key with
  | zero =>
    have empty : row = 0 := by omega
    subst row
    rw [standalone_cfg_g3_cache_empty_zero_row, region_co_reach_pointed_number_empty]
    rfl
  | succ steps ih =>
    rw [standaloneCfgG3Cache]
    by_cases new : row = steps + 1
    · subst row
      rw [standalone_cfg_g3_store_written_row]
      exact standalone_cfg_g3_whole_row_count bound capacity (steps + 1) key _ positive (by omega) frame
        (fun s _ _ => standalone_cfg_g3_cache_full_support bound capacity steps s)
        (fun s _ earlier m => ih s m (by omega) (by omega))
    · rw [standalone_cfg_g3_store_other_row bound capacity (steps + 1) row _ new]
      exact ih row key (by omega) (by omega)

abbrev StandaloneCfgG3Storage := Nat → StandaloneCfgG2Storage

def standaloneCfgG3CapacityStep (bound : Nat) (stored : StandaloneCfgG3Storage) (capacity : Nat) : StandaloneCfgG3Storage :=
  let zeroed := fun row => if row = 0 then some [] else stored capacity row
  let out := (List.range' 1 (bound - capacity)).foldl (standaloneCfgG3StoreStep bound capacity) zeroed
  fun actual => if actual = capacity then out else stored actual

def standaloneCfgG3OuterCache (bound steps : Nat) : StandaloneCfgG3Storage :=
  (List.range' 1 steps).foldl (standaloneCfgG3CapacityStep bound) (fun _ _ => none)

def standaloneCfgG3Program (bound : Nat) : StandaloneCfgG3Storage := standaloneCfgG3OuterCache bound (bound - 1)

/-- The source uses keys (vertices,capacity); the internal currying is
capacity then vertices. This getter preserves the literal key roles. -/
def standaloneCfgG3SourceDictionary (bound : Nat) (key : Nat × Nat) : Option StandaloneCfgBlockDictionary :=
  standaloneCfgG3Program bound key.snd key.fst

theorem standalone_cfg_g3_capacity_step_other (bound capacity other : Nat)
    (stored : StandaloneCfgG3Storage) (different : other ≠ capacity) :
    standaloneCfgG3CapacityStep bound stored capacity other = stored other := by
  simp only [standaloneCfgG3CapacityStep, ite_eq_right different]

theorem standalone_cfg_g3_capacity_step_fresh (bound capacity : Nat)
    (stored : StandaloneCfgG3Storage) (fresh : ∀ row, stored capacity row = none) :
    standaloneCfgG3CapacityStep bound stored capacity capacity = standaloneCfgG3CapacityProgram bound capacity := by
  simp only [standaloneCfgG3CapacityStep, ite_true]
  unfold standaloneCfgG3CapacityProgram
  apply congrArg (fun initial => (List.range' 1 (bound - capacity)).foldl (standaloneCfgG3StoreStep bound capacity) initial)
  funext row
  rw [fresh row]
  rfl

theorem standalone_cfg_g3_outer_exact_capacity (bound steps capacity : Nat) :
    standaloneCfgG3OuterCache bound steps capacity =
      if 0 < capacity ∧ capacity ≤ steps then standaloneCfgG3CapacityProgram bound capacity else fun _ => none := by
  induction steps generalizing capacity with
  | zero =>
    rw [ite_eq_right (by omega : ¬ (0 < capacity ∧ capacity ≤ 0))]
    rfl
  | succ steps ih =>
    unfold standaloneCfgG3OuterCache
    rw [List.range'_1_concat, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    change standaloneCfgG3CapacityStep bound (standaloneCfgG3OuterCache bound steps) (1 + steps) capacity = _
    by_cases new : capacity = 1 + steps
    · subst capacity
      rw [standalone_cfg_g3_capacity_step_fresh bound (1 + steps) _ (by
        intro row
        rw [ih (1 + steps),
          ite_eq_right (by omega : ¬ (0 < 1 + steps ∧ 1 + steps ≤ steps))]),
        ite_eq_left (by omega : 0 < 1 + steps ∧ 1 + steps ≤ steps + 1)]
    · rw [standalone_cfg_g3_capacity_step_other bound (1 + steps) capacity _ new, ih capacity]
      by_cases within : 0 < capacity ∧ capacity ≤ steps
      · rw [ite_eq_left within, ite_eq_left (by omega : 0 < capacity ∧ capacity ≤ steps + 1)]
      · rw [ite_eq_right within, ite_eq_right (by omega : ¬ (0 < capacity ∧ capacity ≤ steps + 1))]

theorem standalone_cfg_g3_program_exact_source_frame (bound capacity row : Nat)
    (positive : 0 < capacity) (frame : capacity < bound) :
    standaloneCfgG3SourceDictionary bound (row, capacity) = standaloneCfgG3Cache bound capacity (bound - capacity) row := by
  rw [standaloneCfgG3SourceDictionary, standaloneCfgG3Program,
    standalone_cfg_g3_outer_exact_capacity bound (bound - 1) capacity,
    ite_eq_left (by omega : 0 < capacity ∧ capacity ≤ bound - 1), standalone_cfg_g3_capacity_actual_schedule]

theorem standalone_cfg_g3_program_whole_count (bound capacity row key : Nat)
    (positive : 0 < capacity) (frame : capacity < bound) (written : row + capacity ≤ bound) :
    weightedTableLookup ((standaloneCfgG3SourceDictionary bound (row, capacity)).getD []) key =
      (RegionCoReachPointedAssemblyNumber capacity row key : Int) := by
  rw [standalone_cfg_g3_program_exact_source_frame bound capacity row positive frame]
  exact standalone_cfg_g3_actual_cache_whole_count bound capacity (bound - capacity) row key positive (by omega) (by omega)

theorem standalone_cfg_g3_program_direct_read_present (bound capacity row : Nat)
    (positive : 0 < capacity) (frame : capacity < bound) (written : row + capacity ≤ bound) :
    ∃ table, standaloneCfgG3SourceDictionary bound (row, capacity) = some table := by
  rw [standalone_cfg_g3_program_exact_source_frame bound capacity row positive frame]
  exact standalone_cfg_g3_every_earlier_direct_read_present bound capacity (bound - capacity) row (by omega)

end ReducibleFlow.Formal

