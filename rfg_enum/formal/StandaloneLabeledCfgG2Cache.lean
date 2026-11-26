module
public import StandaloneLabeledCfgG2Rows

@[expose] public section

/-! Actual increasing G2 rows, initialized G2[0]={0:1}, every earlier
direct dictionary access, exact written-row coverage, unique scalar keys
and source nmax-1 exclusive limit. Count inversion remains separate. -/
namespace ReducibleFlow.Formal

abbrev StandaloneCfgG2Storage := Nat → Option StandaloneCfgBlockDictionary

def standaloneCfgG2Initial : StandaloneCfgG2Storage :=
  fun row => if row = 0 then some [(0, 1)] else none

def standaloneCfgG2StoreStep (bound : Nat) (stored : StandaloneCfgG2Storage) (vertices : Nat) : StandaloneCfgG2Storage :=
  let out := standaloneCfgG2Row bound vertices (fun row => (stored row).getD [])
  fun row => if row = vertices then some out else stored row

def standaloneCfgG2Cache (bound : Nat) : Nat → StandaloneCfgG2Storage
  | 0 => standaloneCfgG2Initial
  | steps + 1 => standaloneCfgG2StoreStep bound (standaloneCfgG2Cache bound steps) (steps + 1)

def standaloneCfgG2Program (bound : Nat) : StandaloneCfgG2Storage :=
  (List.range' 1 (bound - 2)).foldl (standaloneCfgG2StoreStep bound) standaloneCfgG2Initial

theorem standalone_cfg_g2_store_written_row (bound vertices : Nat) (stored : StandaloneCfgG2Storage) :
    standaloneCfgG2StoreStep bound stored vertices vertices =
      some (standaloneCfgG2Row bound vertices (fun row => (stored row).getD [])) := by
  simp only [standaloneCfgG2StoreStep, ite_true]

theorem standalone_cfg_g2_store_other_row (bound vertices row : Nat) (stored : StandaloneCfgG2Storage)
    (other : row ≠ vertices) : standaloneCfgG2StoreStep bound stored vertices row = stored row := by
  simp only [standaloneCfgG2StoreStep, ite_eq_right other]

theorem standalone_cfg_g2_cache_actual_schedule (bound steps : Nat) :
    standaloneCfgG2Cache bound steps = (List.range' 1 steps).foldl (standaloneCfgG2StoreStep bound) standaloneCfgG2Initial := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    rw [List.range'_1_concat, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, standaloneCfgG2Cache, ih, Nat.add_comm 1 steps]

theorem standalone_cfg_g2_program_actual_schedule (bound : Nat) :
    standaloneCfgG2Program bound = standaloneCfgG2Cache bound (bound - 2) :=
  (standalone_cfg_g2_cache_actual_schedule bound (bound - 2)).symm

theorem standalone_cfg_g2_cache_exact_written_rows (bound steps row : Nat) :
    (standaloneCfgG2Cache bound steps row).isSome = decide (row ≤ steps) := by
  induction steps with
  | zero =>
    unfold standaloneCfgG2Cache standaloneCfgG2Initial
    by_cases empty : row = 0
    · subst row; rfl
    · rw [ite_eq_right empty, Option.isSome_none, decide_eq_false (by omega : ¬ row ≤ 0)]
  | succ steps ih =>
    rw [standaloneCfgG2Cache]
    by_cases new : row = steps + 1
    · subst row
      rw [standalone_cfg_g2_store_written_row]
      rw [Option.isSome_some, decide_eq_true (Nat.le_refl _)]
    · rw [standalone_cfg_g2_store_other_row bound (steps + 1) row _ new, ih]
      by_cases within : row ≤ steps
      · rw [decide_eq_true within, decide_eq_true (by omega : row ≤ steps + 1)]
      · rw [decide_eq_false within, decide_eq_false (by omega : ¬ row ≤ steps + 1)]

theorem standalone_cfg_g2_every_earlier_direct_read_present (bound steps coVertices : Nat)
    (earlier : coVertices < steps + 1) :
    ∃ table, standaloneCfgG2Cache bound steps coVertices = some table := by
  have present := standalone_cfg_g2_cache_exact_written_rows bound steps coVertices
  rw [decide_eq_true (by omega : coVertices ≤ steps)] at present
  cases stored : standaloneCfgG2Cache bound steps coVertices with
  | none => rw [stored] at present; contradiction
  | some table => exact ⟨table, rfl⟩

theorem standalone_cfg_g2_cache_initial_zero (bound steps : Nat) :
    standaloneCfgG2Cache bound steps 0 = some [(0, 1)] := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    rw [standaloneCfgG2Cache, standalone_cfg_g2_store_other_row bound (steps + 1) 0 _ (by omega), ih]

theorem standalone_cfg_g2_cache_entire_dictionary_unique (bound steps row : Nat)
    (table : StandaloneCfgBlockDictionary) (stored : standaloneCfgG2Cache bound steps row = some table) :
    (table.map Prod.fst).Nodup := by
  induction steps with
  | zero =>
    unfold standaloneCfgG2Cache standaloneCfgG2Initial at stored
    by_cases empty : row = 0
    · rw [ite_eq_left empty] at stored
      cases Option.some.inj stored
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self]
    · rw [ite_eq_right empty] at stored; contradiction
  | succ steps ih =>
    rw [standaloneCfgG2Cache] at stored
    by_cases new : row = steps + 1
    · subst row
      rw [standalone_cfg_g2_store_written_row] at stored
      cases Option.some.inj stored
      exact standalone_cfg_g2_entire_row_unique _ _ _
    · rw [standalone_cfg_g2_store_other_row bound (steps + 1) row _ new] at stored
      exact ih stored

theorem standalone_cfg_g2_cache_actual_first_row_request (bound steps : Nat) :
    standaloneCfgDictionaryRead ((standaloneCfgG2Cache bound steps 0).getD []) 0 = 1 := by
  rw [standalone_cfg_g2_cache_initial_zero]
  rfl

theorem standalone_cfg_g2_source_outer_vertices_bound (bound vertices : Nat)
    (member : vertices ∈ List.range' 1 (bound - 2)) :
    0 < vertices ∧ vertices + 2 ≤ bound := by
  have within := List.mem_range'.mp member
  omega

end ReducibleFlow.Formal

