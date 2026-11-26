module
public import StandaloneLabeledCfgS2Exports
public import PointedCoReachAssemblyRecurrence

@[expose] public section

/-! Literal G3 capacity/row seed and nested sparse subtraction. Its
pointed-exit subset factor, unshifted seed and empty zero row are retained. -/
namespace ReducibleFlow.Formal

def standaloneCfgG3SeedEntries (bound capacity vertices : Nat) : StandaloneCfgBlockDictionary :=
  ((List.range' 1 vertices).filter (fun blocks => decide (standaloneCfgG2Reachable bound vertices blocks capacity ≠ 0))).map
    (fun blocks => (blocks, standaloneCfgG2Reachable bound vertices blocks capacity))

def standaloneCfgG3Seed (bound capacity vertices : Nat) : StandaloneCfgBlockDictionary :=
  (List.range' 1 vertices).foldl (fun out blocks =>
    let value := standaloneCfgG2Reachable bound vertices blocks capacity
    if value = 0 then out else standaloneCfgDictionaryWrite (blocks, value) out) []

theorem standalone_cfg_g3_seed_literal_assignments (bound capacity vertices : Nat) :
    standaloneCfgG3Seed bound capacity vertices =
      (standaloneCfgG3SeedEntries bound capacity vertices).foldl (fun out entry => standaloneCfgDictionaryWrite entry out) [] := by
  unfold standaloneCfgG3Seed standaloneCfgG3SeedEntries
  rw [List.foldl_map, List.foldl_filter]
  apply congrArg (fun step => (List.range' 1 vertices).foldl step [])
  funext out blocks
  by_cases zero : standaloneCfgG2Reachable bound vertices blocks capacity = 0 <;> simp [zero]

theorem standalone_cfg_g3_seed_unique (bound capacity vertices : Nat) :
    ((standaloneCfgG3SeedEntries bound capacity vertices).map Prod.fst).Nodup := by
  unfold standaloneCfgG3SeedEntries
  simp only [List.map_map, Function.comp_def]
  change (List.map id ((List.range' 1 vertices).filter (fun blocks => decide
    (standaloneCfgG2Reachable bound vertices blocks capacity ≠ 0)))).Nodup
  rw [List.map_id]
  have unique : (List.range' 1 vertices).Nodup := by
    rw [List.range'_eq_map_range]
    exact nodup_map_on List.nodup_range (fun _ _ _ _ same => by omega)
  exact List.Pairwise.filter _ unique

theorem standalone_cfg_g3_seed_whole_assignments (bound capacity vertices : Nat) :
    standaloneCfgG3Seed bound capacity vertices = standaloneCfgG3SeedEntries bound capacity vertices := by
  rw [standalone_cfg_g3_seed_literal_assignments,
    standalone_cfg_dictionary_fresh_assignment_loop _ [] (standalone_cfg_g3_seed_unique bound capacity vertices)
      (by intro entry member; exact List.not_mem_nil)]
  rfl

def standaloneCfgG3SubtractionEntries (bound capacity vertices : Nat)
    (prior : Nat → StandaloneCfgBlockDictionary) : StandaloneCfgBlockDictionary :=
  (List.range' 1 (vertices - 1)).flatMap (fun s => (prior s).flatMap (fun co =>
    if co.snd = 0 then [] else (List.range' 1 (vertices - s)).filterMap (fun blocks =>
      let rest := standaloneCfgG2Reachable bound (vertices - s) blocks (capacity + s)
      if rest = 0 then none else some (co.fst + blocks, (Binomial (vertices - 1) (s - 1) : Int) * co.snd * rest))))

def standaloneCfgG3Row (bound capacity vertices : Nat)
    (prior : Nat → StandaloneCfgBlockDictionary) : StandaloneCfgBlockDictionary :=
  (List.range' 1 (vertices - 1)).foldl (fun out s => (prior s).foldl (fun cells co =>
    if co.snd = 0 then cells else (List.range' 1 (vertices - s)).foldl (fun stored blocks =>
      let rest := standaloneCfgG2Reachable bound (vertices - s) blocks (capacity + s)
      if rest = 0 then stored else
        let key := co.fst + blocks
        standaloneCfgDictionaryWrite (key, standaloneCfgDictionaryRead stored key -
          (Binomial (vertices - 1) (s - 1) : Int) * co.snd * rest) stored) cells) out)
    (standaloneCfgG3Seed bound capacity vertices)

theorem standalone_cfg_g3_whole_literal_subtraction_loop (bound capacity vertices : Nat)
    (prior : Nat → StandaloneCfgBlockDictionary) :
    standaloneCfgG3Row bound capacity vertices prior =
      (standaloneCfgG3SubtractionEntries bound capacity vertices prior).foldl (fun out entry =>
        standaloneCfgDictionaryWrite (entry.fst, standaloneCfgDictionaryRead out entry.fst - entry.snd) out)
        (standaloneCfgG3Seed bound capacity vertices) := by
  unfold standaloneCfgG3Row standaloneCfgG3SubtractionEntries
  rw [List.foldl_flatMap]
  apply congrArg (fun step => (List.range' 1 (vertices - 1)).foldl step (standaloneCfgG3Seed bound capacity vertices))
  funext out s
  rw [List.foldl_flatMap]
  apply congrArg (fun step => (prior s).foldl step out)
  funext cells co
  by_cases zero : co.snd = 0
  · rw [ite_eq_left zero, ite_eq_left zero, List.foldl_nil]
  · rw [ite_eq_right zero, ite_eq_right zero, List.foldl_filterMap]
    apply congrArg (fun step => (List.range' 1 (vertices - s)).foldl step cells)
    funext stored blocks
    dsimp only
    by_cases absent : standaloneCfgG2Reachable bound (vertices - s) blocks (capacity + s) = 0
    · rw [ite_eq_left absent, ite_eq_left absent]
    · rw [ite_eq_right absent, ite_eq_right absent]

theorem standalone_cfg_g3_entire_row_lookup (bound capacity vertices : Nat)
    (prior : Nat → StandaloneCfgBlockDictionary) (key : Nat) :
    weightedTableLookup (standaloneCfgG3Row bound capacity vertices prior) key =
      weightedTableLookup (standaloneCfgG3SeedEntries bound capacity vertices) key -
        weightedTableLookup (standaloneCfgG3SubtractionEntries bound capacity vertices prior) key := by
  rw [standalone_cfg_g3_whole_literal_subtraction_loop, standalone_cfg_dictionary_subtraction_loop_lookup,
    standalone_cfg_g3_seed_whole_assignments]

theorem standalone_cfg_g3_entire_row_unique (bound capacity vertices : Nat)
    (prior : Nat → StandaloneCfgBlockDictionary) :
    ((standaloneCfgG3Row bound capacity vertices prior).map Prod.fst).Nodup := by
  rw [standalone_cfg_g3_whole_literal_subtraction_loop]
  apply standalone_cfg_dictionary_subtraction_loop_unique
  rw [standalone_cfg_g3_seed_whole_assignments]
  exact standalone_cfg_g3_seed_unique bound capacity vertices

theorem standalone_cfg_g3_seed_whole_observation (bound capacity vertices : Nat) (observe : Nat → Int) :
    weightedTableObservation (standaloneCfgG3SeedEntries bound capacity vertices) observe =
      ((List.range' 1 vertices).map (fun blocks =>
        standaloneCfgG2Reachable bound vertices blocks capacity * observe blocks)).sum := by
  unfold weightedTableObservation standaloneCfgG3SeedEntries
  rw [List.map_map, filtered_weighted_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro blocks _
  dsimp only [Function.comp_def]
  by_cases present : standaloneCfgG2Reachable bound vertices blocks capacity ≠ 0
  · rw [ite_eq_left present]
  · rw [ite_eq_right present,
      (show standaloneCfgG2Reachable bound vertices blocks capacity = 0 from Classical.byContradiction present), Int.zero_mul]

theorem standalone_cfg_g3_seed_whole_count (bound capacity vertices key : Nat)
    (positive : 0 < capacity) (nonempty : 0 < vertices) (frame : vertices + capacity ≤ bound) :
    weightedTableLookup (standaloneCfgG3SeedEntries bound capacity vertices) key =
      (RegionReachablePoolAssemblyNumber capacity vertices key : Int) := by
  rw [weightedTableLookup, standalone_cfg_g3_seed_whole_observation]
  have converted : ((List.range' 1 vertices).map (fun blocks =>
      standaloneCfgG2Reachable bound vertices blocks capacity * (if blocks = key then 1 else 0))).sum =
      ((List.range' 1 vertices).map (fun blocks =>
        (RegionReachablePoolAssemblyNumber capacity vertices blocks : Int) * (if 0 + blocks = key then 1 else 0))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro blocks member
    have within := List.mem_range'.mp member
    rw [standalone_cfg_g2_actual_A_count bound vertices blocks capacity positive frame (by omega), Nat.zero_add]
  rw [converted, standalone_cfg_g2_rest_key_count]
  by_cases nonzero : 0 < key
  · rw [ite_eq_left nonzero, Nat.sub_zero]
  · have empty : key = 0 := by omega
    subst key
    rw [ite_eq_right (by omega : ¬ 0 < 0), region_reachable_pool_zero_column_integer,
      ite_eq_right (by omega : vertices ≠ 0)]

theorem standalone_cfg_g3_seed_full_support (bound capacity vertices : Nat) :
    ∀ cell ∈ standaloneCfgG3SeedEntries bound capacity vertices, 0 < cell.fst ∧ cell.fst ≤ vertices := by
  intro cell member
  obtain ⟨blocks, present, rfl⟩ := List.mem_map.mp member
  have within := List.mem_range'.mp (List.mem_filter.mp present).1
  exact ⟨by omega, by omega⟩

theorem standalone_cfg_g3_subtraction_full_support (bound capacity vertices : Nat)
    (prior : Nat → StandaloneCfgBlockDictionary)
    (support : ∀ s, 0 < s → s < vertices → ∀ cell ∈ prior s, cell.fst ≤ s) :
    ∀ cell ∈ standaloneCfgG3SubtractionEntries bound capacity vertices prior,
      0 < cell.fst ∧ cell.fst ≤ vertices := by
  intro cell member
  obtain ⟨s, outer, middle⟩ := List.mem_flatMap.mp member
  obtain ⟨co, previous, branch⟩ := List.mem_flatMap.mp middle
  have within := List.mem_range'.mp outer
  have coBound := support s (by omega) (by omega) co previous
  by_cases zero : co.snd = 0
  · rw [ite_eq_left zero] at branch; cases branch
  · rw [ite_eq_right zero] at branch
    obtain ⟨blocks, restRange, same⟩ := List.mem_filterMap.mp branch
    have restBound := List.mem_range'.mp restRange
    dsimp only at same
    by_cases absent : standaloneCfgG2Reachable bound (vertices - s) blocks (capacity + s) = 0
    · rw [ite_eq_left absent] at same; contradiction
    · rw [ite_eq_right absent] at same
      have equal := Option.some.inj same
      subst cell
      exact ⟨by omega, by omega⟩

theorem standalone_cfg_g3_row_full_support (bound capacity vertices : Nat)
    (prior : Nat → StandaloneCfgBlockDictionary)
    (support : ∀ s, 0 < s → s < vertices → ∀ cell ∈ prior s, cell.fst ≤ s) :
    ∀ cell ∈ standaloneCfgG3Row bound capacity vertices prior, 0 < cell.fst ∧ cell.fst ≤ vertices := by
  rw [standalone_cfg_g3_whole_literal_subtraction_loop, standalone_cfg_g3_seed_whole_assignments]
  exact standalone_cfg_dictionary_subtraction_loop_support _ _ (fun key => 0 < key ∧ key ≤ vertices)
    (standalone_cfg_g3_subtraction_full_support bound capacity vertices prior support)
    (standalone_cfg_g3_seed_full_support bound capacity vertices)

end ReducibleFlow.Formal

