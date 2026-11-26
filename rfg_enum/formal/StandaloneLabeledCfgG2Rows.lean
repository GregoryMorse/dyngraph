module
public import StandaloneLabeledCfgSparseDictionary
public import Init.Data.Int.Bitwise.Lemmas

@[expose] public section

/-! ACTUAL G2 sparse row: guarded seed assignments and ordered
co-vertices/items/rest-block subtraction writes. All written cells and
signed zero/cancellation cases are retained. The complete row observation
is connected to the native A state, never an assumed reachable callback. -/
namespace ReducibleFlow.Formal

abbrev StandaloneCfgBlockDictionary := FiniteWeightedTable Nat

def standaloneCfgG2Reachable (bound vertices blocks capacity : Nat) : Int :=
  standaloneCfgProgramState bound (.reachable capacity vertices blocks)

def standaloneCfgG2SeedEntries (bound vertices : Nat) : StandaloneCfgBlockDictionary :=
  ((List.range' 1 vertices).filter (fun blocks => decide (standaloneCfgG2Reachable bound vertices blocks 1 ≠ 0))).map
    (fun blocks => (blocks, standaloneCfgG2Reachable bound vertices blocks 1 <<< vertices))

def standaloneCfgG2Seed (bound vertices : Nat) : StandaloneCfgBlockDictionary :=
  (List.range' 1 vertices).foldl (fun out blocks =>
    let value := standaloneCfgG2Reachable bound vertices blocks 1
    if value = 0 then out else standaloneCfgDictionaryWrite (blocks, value <<< vertices) out) []

theorem standalone_cfg_g2_seed_literal_assignments (bound vertices : Nat) :
    standaloneCfgG2Seed bound vertices =
      (standaloneCfgG2SeedEntries bound vertices).foldl (fun out entry => standaloneCfgDictionaryWrite entry out) [] := by
  unfold standaloneCfgG2Seed standaloneCfgG2SeedEntries
  rw [List.foldl_map, List.foldl_filter]
  apply congrArg (fun step => (List.range' 1 vertices).foldl step [])
  funext out blocks
  by_cases zero : standaloneCfgG2Reachable bound vertices blocks 1 = 0 <;> simp [zero]

theorem standalone_cfg_g2_seed_entries_unique (bound vertices : Nat) :
    ((standaloneCfgG2SeedEntries bound vertices).map Prod.fst).Nodup := by
  unfold standaloneCfgG2SeedEntries
  simp only [List.map_map, Function.comp_def]
  change (List.map id ((List.range' 1 vertices).filter (fun blocks => decide (standaloneCfgG2Reachable bound vertices blocks 1 ≠ 0)))).Nodup
  rw [List.map_id]
  have inputUnique : (List.range' 1 vertices).Nodup := by
    rw [List.range'_eq_map_range]
    exact nodup_map_on List.nodup_range (fun _ _ _ _ same => by omega)
  exact List.Pairwise.filter _ inputUnique

theorem standalone_cfg_g2_seed_complete_written_row (bound vertices : Nat) :
    standaloneCfgG2Seed bound vertices = standaloneCfgG2SeedEntries bound vertices := by
  rw [standalone_cfg_g2_seed_literal_assignments,
    standalone_cfg_dictionary_fresh_assignment_loop _ [] (standalone_cfg_g2_seed_entries_unique bound vertices)
      (by intro entry member; exact List.not_mem_nil)]
  rfl

theorem standalone_cfg_g2_seed_shift_literal (value : Int) (vertices : Nat) :
    value <<< vertices = value * (2 ^ vertices : Nat) := Int.shiftLeft_eq' value vertices

def standaloneCfgG2SubtractionEntries (bound vertices : Nat) (prior : Nat → StandaloneCfgBlockDictionary) :
    StandaloneCfgBlockDictionary :=
  (List.range vertices).flatMap (fun coVertices => (prior coVertices).flatMap (fun co =>
    if co.snd = 0 then [] else (List.range' 1 (vertices - coVertices)).filterMap (fun restBlocks =>
      let rest := standaloneCfgG2Reachable bound (vertices - coVertices) restBlocks (1 + coVertices)
      if rest = 0 then none else some (co.fst + restBlocks, (Binomial vertices coVertices : Int) * co.snd * rest))))

def standaloneCfgG2Row (bound vertices : Nat) (prior : Nat → StandaloneCfgBlockDictionary) : StandaloneCfgBlockDictionary :=
  (List.range vertices).foldl (fun out coVertices => (prior coVertices).foldl (fun cells co =>
    if co.snd = 0 then cells else (List.range' 1 (vertices - coVertices)).foldl (fun stored restBlocks =>
      let rest := standaloneCfgG2Reachable bound (vertices - coVertices) restBlocks (1 + coVertices)
      if rest = 0 then stored else
        let key := co.fst + restBlocks
        standaloneCfgDictionaryWrite (key, standaloneCfgDictionaryRead stored key -
          (Binomial vertices coVertices : Int) * co.snd * rest) stored) cells) out) (standaloneCfgG2Seed bound vertices)

theorem standalone_cfg_g2_whole_literal_subtraction_loop (bound vertices : Nat) (prior : Nat → StandaloneCfgBlockDictionary) :
    standaloneCfgG2Row bound vertices prior =
      (standaloneCfgG2SubtractionEntries bound vertices prior).foldl (fun out entry =>
        standaloneCfgDictionaryWrite (entry.fst, standaloneCfgDictionaryRead out entry.fst - entry.snd) out)
        (standaloneCfgG2Seed bound vertices) := by
  unfold standaloneCfgG2Row standaloneCfgG2SubtractionEntries
  rw [List.foldl_flatMap]
  apply congrArg (fun step => (List.range vertices).foldl step (standaloneCfgG2Seed bound vertices))
  funext out coVertices
  rw [List.foldl_flatMap]
  apply congrArg (fun step => (prior coVertices).foldl step out)
  funext cells co
  by_cases zero : co.snd = 0
  · rw [ite_eq_left zero, ite_eq_left zero, List.foldl_nil]
  · rw [ite_eq_right zero, ite_eq_right zero, List.foldl_filterMap]
    apply congrArg (fun step => (List.range' 1 (vertices - coVertices)).foldl step cells)
    funext stored restBlocks
    dsimp only
    by_cases absent : standaloneCfgG2Reachable bound (vertices - coVertices) restBlocks (1 + coVertices) = 0
    · rw [ite_eq_left absent, ite_eq_left absent]
    · rw [ite_eq_right absent, ite_eq_right absent]

theorem standalone_cfg_g2_entire_row_lookup (bound vertices : Nat) (prior : Nat → StandaloneCfgBlockDictionary) (key : Nat) :
    weightedTableLookup (standaloneCfgG2Row bound vertices prior) key =
      weightedTableLookup (standaloneCfgG2SeedEntries bound vertices) key -
        weightedTableLookup (standaloneCfgG2SubtractionEntries bound vertices prior) key := by
  rw [standalone_cfg_g2_whole_literal_subtraction_loop, standalone_cfg_dictionary_subtraction_loop_lookup,
    standalone_cfg_g2_seed_complete_written_row]

theorem standalone_cfg_g2_entire_row_unique (bound vertices : Nat) (prior : Nat → StandaloneCfgBlockDictionary) :
    ((standaloneCfgG2Row bound vertices prior).map Prod.fst).Nodup := by
  rw [standalone_cfg_g2_whole_literal_subtraction_loop]
  apply standalone_cfg_dictionary_subtraction_loop_unique
  rw [standalone_cfg_g2_seed_complete_written_row]
  exact standalone_cfg_g2_seed_entries_unique bound vertices

theorem standalone_cfg_g2_actual_row_getter (bound vertices : Nat) (prior : Nat → StandaloneCfgBlockDictionary) (key : Nat) :
    standaloneCfgDictionaryRead (standaloneCfgG2Row bound vertices prior) key =
      weightedTableLookup (standaloneCfgG2SeedEntries bound vertices) key -
        weightedTableLookup (standaloneCfgG2SubtractionEntries bound vertices prior) key := by
  rw [standalone_cfg_dictionary_read_whole_lookup _ (standalone_cfg_g2_entire_row_unique bound vertices prior),
    standalone_cfg_g2_entire_row_lookup]

theorem standalone_cfg_g2_actual_A_count (bound vertices blocks capacity : Nat)
    (positive : 0 < capacity) (frame : vertices + capacity ≤ bound) (column : blocks ≤ bound) :
    standaloneCfgG2Reachable bound vertices blocks capacity = (RegionReachablePoolAssemblyNumber capacity vertices blocks : Int) :=
  standalone_cfg_program_state_exact bound (.reachable capacity vertices blocks) ⟨positive, frame, column⟩

theorem standalone_cfg_g2_actual_rest_A_count (bound vertices coVertices restBlocks : Nat)
    (earlier : coVertices < vertices) (frame : vertices + 1 ≤ bound) (column : restBlocks ≤ vertices - coVertices) :
    standaloneCfgG2Reachable bound (vertices - coVertices) restBlocks (1 + coVertices) =
      (RegionReachablePoolAssemblyNumber (1 + coVertices) (vertices - coVertices) restBlocks : Int) :=
  standalone_cfg_g2_actual_A_count bound _ _ _ (by omega) (by omega) (by omega)

end ReducibleFlow.Formal

