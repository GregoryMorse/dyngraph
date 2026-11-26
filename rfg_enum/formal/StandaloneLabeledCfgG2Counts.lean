module
public import StandaloneLabeledCfgG2Observations

@[expose] public section

/-! Complete scalar-key conversion of the actual sparse G2 subtraction
into the original sink-assembly counting recurrence, and derived actual
row-cache count models. No cache/producer correctness premise is assumed
by the executable-cache theorem. -/
namespace ReducibleFlow.Formal

theorem standalone_cfg_g2_rest_key_count (capacity vertices previous key : Nat) :
    ((List.range' 1 vertices).map (fun blocks =>
      (RegionReachablePoolAssemblyNumber capacity vertices blocks : Int) *
        (if previous + blocks = key then 1 else 0))).sum =
      if previous < key then (RegionReachablePoolAssemblyNumber capacity vertices (key - previous) : Int) else 0 := by
  by_cases lower : previous < key
  · rw [ite_eq_left lower]
    by_cases bounded : key - previous ≤ vertices
    · have present : key - previous ∈ List.range' 1 vertices :=
        List.mem_range'.mpr ⟨key - previous - 1, by omega, by omega⟩
      have terms : (List.range' 1 vertices).map (fun blocks =>
          (RegionReachablePoolAssemblyNumber capacity vertices blocks : Int) *
            (if previous + blocks = key then 1 else 0)) =
          (List.range' 1 vertices).map (fun blocks => if blocks = key - previous then
            (RegionReachablePoolAssemblyNumber capacity vertices (key - previous) : Int) else 0) := by
        apply List.map_congr_left
        intro blocks _
        by_cases same : blocks = key - previous
        · subst blocks
          rw [ite_eq_left (by omega : previous + (key - previous) = key), ite_eq_left rfl, Int.mul_one]
        · rw [ite_eq_right (by omega : previous + blocks ≠ key), ite_eq_right same, Int.mul_zero]
      rw [terms]
      have unique : (List.range' 1 vertices).Nodup := by
        rw [List.range'_eq_map_range]
        exact nodup_map_on List.nodup_range (fun _ _ _ _ same => by omega)
      exact sum_map_single_integer unique _ present _
    · rw [region_reachable_pool_number_above_size capacity vertices (key - previous) (by omega), Int.natCast_zero]
      have zero : (List.range' 1 vertices).map (fun blocks =>
          (RegionReachablePoolAssemblyNumber capacity vertices blocks : Int) *
            (if previous + blocks = key then 1 else 0)) = (List.range' 1 vertices).map (fun _ => 0) := by
        apply List.map_congr_left
        intro blocks member
        have within := List.mem_range'.mp member
        rw [ite_eq_right (by omega : previous + blocks ≠ key), Int.mul_zero]
      rw [zero, sum_map_zero_integer]
  · rw [ite_eq_right lower]
    have zero : (List.range' 1 vertices).map (fun blocks =>
        (RegionReachablePoolAssemblyNumber capacity vertices blocks : Int) *
          (if previous + blocks = key then 1 else 0)) = (List.range' 1 vertices).map (fun _ => 0) := by
      apply List.map_congr_left
      intro blocks member
      have within := List.mem_range'.mp member
      rw [ite_eq_right (by omega : previous + blocks ≠ key), Int.mul_zero]
    rw [zero, sum_map_zero_integer]

theorem standalone_cfg_g2_actual_rest_key_sum (bound vertices s previous key : Nat)
    (earlier : s < vertices) (frame : vertices + 1 ≤ bound) :
    ((List.range' 1 (vertices - s)).map (fun blocks =>
      standaloneCfgG2Reachable bound (vertices - s) blocks (1 + s) *
        (if previous + blocks = key then 1 else 0))).sum =
      if previous < key then (RegionReachablePoolAssemblyNumber (1 + s) (vertices - s) (key - previous) : Int) else 0 := by
  refine Eq.trans (congrArg List.sum (List.map_congr_left (fun blocks member => ?_)))
    (standalone_cfg_g2_rest_key_count (1 + s) (vertices - s) previous key)
  have within := List.mem_range'.mp member
  rw [standalone_cfg_g2_actual_rest_A_count bound vertices s blocks earlier frame (by omega)]

theorem standalone_cfg_g2_actual_items_count_convolution (bound vertices s key : Nat)
    (prior : StandaloneCfgBlockDictionary) (earlier : s < vertices) (frame : vertices + 1 ≤ bound)
    (support : ∀ cell ∈ prior, cell.fst ≤ s)
    (counts : ∀ m, weightedTableLookup prior m = (RegionCoReachSinkAssemblyNumber 1 s m : Int)) :
    weightedTableObservation prior (fun m =>
      ((List.range' 1 (vertices - s)).map (fun blocks =>
        standaloneCfgG2Reachable bound (vertices - s) blocks (1 + s) *
          (if m + blocks = key then 1 else 0))).sum) = coSinkBlockConvolution 1 s (vertices - s) key := by
  rw [weighted_table_supported_observation prior (List.range (s + 1)) List.nodup_range
      (fun cell member => List.mem_range.mpr (by have bounded := support cell member; omega)),
    ← standalone_cfg_prefix_as_range]
  unfold coSinkBlockConvolution
  apply int_prefix_sum_congr
  intro m _
  rw [counts m, standalone_cfg_g2_actual_rest_key_sum bound vertices s m key earlier frame]
  by_cases lower : m < key
  · rw [ite_eq_left lower, ite_eq_left (by omega : m ≤ key)]
  · rw [ite_eq_right lower]
    by_cases bounded : m ≤ key
    · have same : m = key := by omega
      subst m
      rw [ite_eq_left (Nat.le_refl _), Nat.sub_self,
        region_reachable_pool_zero_column_integer, ite_eq_right (by omega : vertices - s ≠ 0), Int.mul_zero]
    · rw [ite_eq_right bounded]

theorem standalone_cfg_g2_subtraction_whole_count (bound vertices key : Nat)
    (prior : Nat → StandaloneCfgBlockDictionary) (frame : vertices + 1 ≤ bound)
    (support : ∀ s, s < vertices → ∀ cell ∈ prior s, cell.fst ≤ s)
    (counts : ∀ s, s < vertices → ∀ m,
      weightedTableLookup (prior s) m = (RegionCoReachSinkAssemblyNumber 1 s m : Int)) :
    weightedTableLookup (standaloneCfgG2SubtractionEntries bound vertices prior) key =
      IntPrefixSum vertices (fun s => (Binomial vertices s : Int) *
        IntPrefixSum key (fun m => (RegionCoReachSinkAssemblyNumber 1 s m : Int) *
          (RegionReachablePoolAssemblyNumber (1 + s) (vertices - s) (key - m) : Int))) := by
  rw [weightedTableLookup, standalone_cfg_g2_subtraction_entire_observation,
    ← standalone_cfg_prefix_as_range]
  apply int_prefix_sum_congr
  intro s earlier
  rw [standalone_cfg_g2_actual_items_count_convolution bound vertices s key (prior s) earlier frame
      (support s earlier) (counts s earlier),
    co_sink_block_convolution_nonempty_remainder 1 s (vertices - s) key (by omega)]

theorem standalone_cfg_g2_whole_row_count (bound vertices key : Nat)
    (prior : Nat → StandaloneCfgBlockDictionary) (nonempty : 0 < vertices) (frame : vertices + 1 ≤ bound)
    (support : ∀ s, s < vertices → ∀ cell ∈ prior s, cell.fst ≤ s)
    (counts : ∀ s, s < vertices → ∀ m,
      weightedTableLookup (prior s) m = (RegionCoReachSinkAssemblyNumber 1 s m : Int)) :
    weightedTableLookup (standaloneCfgG2Row bound vertices prior) key =
      (RegionCoReachSinkAssemblyNumber 1 vertices key : Int) := by
  rw [standalone_cfg_g2_entire_row_lookup, standalone_cfg_g2_seed_whole_count bound vertices key nonempty frame,
    standalone_cfg_g2_subtraction_whole_count bound vertices key prior frame support counts]
  exact (region_co_reach_sink_assembly_number_recurrence 1 vertices key).symm

theorem standalone_cfg_g2_actual_zero_row_count (bound steps key : Nat) :
    weightedTableLookup ((standaloneCfgG2Cache bound steps 0).getD []) key =
      (RegionCoReachSinkAssemblyNumber 1 0 key : Int) := by
  rw [standalone_cfg_g2_cache_initial_zero]
  by_cases empty : key = 0
  · subst key; rw [region_co_reach_sink_number_empty]; rfl
  · rw [region_co_reach_sink_number_above_size 1 0 key (by omega)]
    change (1 : Int) * (if 0 = key then 1 else 0) + 0 = 0
    rw [ite_eq_right (Ne.symm empty), Int.mul_zero, Int.zero_add]

theorem standalone_cfg_g2_actual_cache_whole_count (bound steps row key : Nat)
    (frame : steps + 1 ≤ bound) (written : row ≤ steps) :
    weightedTableLookup ((standaloneCfgG2Cache bound steps row).getD []) key =
      (RegionCoReachSinkAssemblyNumber 1 row key : Int) := by
  induction steps generalizing row key with
  | zero =>
    have empty : row = 0 := by omega
    subst row
    exact standalone_cfg_g2_actual_zero_row_count bound 0 key
  | succ steps ih =>
    rw [standaloneCfgG2Cache]
    by_cases new : row = steps + 1
    · subst row
      rw [standalone_cfg_g2_store_written_row]
      exact standalone_cfg_g2_whole_row_count bound (steps + 1) key _ (by omega) frame
        (fun s _ => standalone_cfg_g2_cache_full_support bound steps s)
        (fun s earlier m => ih s m (by omega) (by omega))
    · rw [standalone_cfg_g2_store_other_row bound (steps + 1) row _ new]
      exact ih row key (by omega) (by omega)

end ReducibleFlow.Formal

