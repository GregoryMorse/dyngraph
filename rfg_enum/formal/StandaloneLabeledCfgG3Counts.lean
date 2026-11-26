module
public import StandaloneLabeledCfgG3Rows

@[expose] public section

/-! Complete pointed scalar convolution for the actual G3 loops. Every
rest key, prior .items coefficient, signed guard and subset factor is
included, then the original pointed counting recurrence is applied. -/
namespace ReducibleFlow.Formal

theorem standalone_cfg_g3_guarded_rest_observation (bound capacity vertices s : Nat)
    (co : Nat × Int) (blocks : List Nat) (observe : Nat → Int) :
    weightedTableObservation (blocks.filterMap (fun restBlocks =>
      let rest := standaloneCfgG2Reachable bound (vertices - s) restBlocks (capacity + s)
      if rest = 0 then none else some (co.fst + restBlocks, (Binomial (vertices - 1) (s - 1) : Int) * co.snd * rest))) observe =
      (blocks.map (fun restBlocks => (Binomial (vertices - 1) (s - 1) : Int) * co.snd *
        standaloneCfgG2Reachable bound (vertices - s) restBlocks (capacity + s) * observe (co.fst + restBlocks))).sum := by
  induction blocks with
  | nil => rfl
  | cons head tail ih =>
    rw [List.filterMap_cons]
    dsimp only
    by_cases zero : standaloneCfgG2Reachable bound (vertices - s) head (capacity + s) = 0
    · rw [ite_eq_left zero]
      simp only [List.map_cons, List.sum_cons, zero, Int.mul_zero, Int.zero_mul, Int.zero_add]
      exact ih
    · rw [ite_eq_right zero]
      change (Binomial (vertices - 1) (s - 1) : Int) * co.snd *
        standaloneCfgG2Reachable bound (vertices - s) head (capacity + s) * observe (co.fst + head) +
        weightedTableObservation _ observe = _
      rw [ih]
      rfl

theorem standalone_cfg_g3_subtraction_entire_observation (bound capacity vertices : Nat)
    (prior : Nat → StandaloneCfgBlockDictionary) (observe : Nat → Int) :
    weightedTableObservation (standaloneCfgG3SubtractionEntries bound capacity vertices prior) observe =
      ((List.range' 1 (vertices - 1)).map (fun s => (Binomial (vertices - 1) (s - 1) : Int) *
        weightedTableObservation (prior s) (fun m =>
          ((List.range' 1 (vertices - s)).map (fun blocks =>
            standaloneCfgG2Reachable bound (vertices - s) blocks (capacity + s) * observe (m + blocks))).sum))).sum := by
  unfold standaloneCfgG3SubtractionEntries
  rw [standalone_cfg_g2_flatmap_observation]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  rw [standalone_cfg_g2_flatmap_observation]
  unfold weightedTableObservation
  rw [← sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro co _
  by_cases zero : co.snd = 0
  · rw [ite_eq_left zero]
    simp only [List.map_nil, List.sum_nil, zero, Int.zero_mul, Int.mul_zero]
  · rw [ite_eq_right zero]
    change weightedTableObservation ((List.range' 1 (vertices - s)).filterMap (fun blocks =>
      let rest := standaloneCfgG2Reachable bound (vertices - s) blocks (capacity + s)
      if rest = 0 then none else some (co.fst + blocks, (Binomial (vertices - 1) (s - 1) : Int) * co.snd * rest))) observe = _
    rw [standalone_cfg_g3_guarded_rest_observation, ← sum_map_mul_left_integer, ← sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro blocks _
    simp only [Int.mul_assoc]

theorem standalone_cfg_g3_actual_rest_key_sum (bound capacity vertices s previous key : Nat)
    (positive : 0 < capacity) (earlier : s < vertices) (frame : vertices + capacity ≤ bound) :
    ((List.range' 1 (vertices - s)).map (fun blocks =>
      standaloneCfgG2Reachable bound (vertices - s) blocks (capacity + s) *
        (if previous + blocks = key then 1 else 0))).sum =
      if previous < key then (RegionReachablePoolAssemblyNumber (capacity + s) (vertices - s) (key - previous) : Int) else 0 := by
  refine Eq.trans (congrArg List.sum (List.map_congr_left (fun blocks member => ?_)))
    (standalone_cfg_g2_rest_key_count (capacity + s) (vertices - s) previous key)
  have within := List.mem_range'.mp member
  rw [standalone_cfg_g2_actual_A_count bound (vertices - s) blocks (capacity + s) (by omega) (by omega) (by omega)]

theorem standalone_cfg_g3_actual_items_count_convolution (bound capacity vertices s key : Nat)
    (prior : StandaloneCfgBlockDictionary) (positive : 0 < capacity) (earlier : s < vertices)
    (frame : vertices + capacity ≤ bound) (support : ∀ cell ∈ prior, cell.fst ≤ s)
    (counts : ∀ m, weightedTableLookup prior m = (RegionCoReachPointedAssemblyNumber capacity s m : Int)) :
    weightedTableObservation prior (fun m =>
      ((List.range' 1 (vertices - s)).map (fun blocks =>
        standaloneCfgG2Reachable bound (vertices - s) blocks (capacity + s) *
          (if m + blocks = key then 1 else 0))).sum) = coPointedBlockConvolution capacity s (vertices - s) key := by
  rw [weighted_table_supported_observation prior (List.range (s + 1)) List.nodup_range
      (fun cell member => List.mem_range.mpr (by have bounded := support cell member; omega)),
    ← standalone_cfg_prefix_as_range]
  unfold coPointedBlockConvolution
  apply int_prefix_sum_congr
  intro m _
  rw [counts m, standalone_cfg_g3_actual_rest_key_sum bound capacity vertices s m key positive earlier frame]
  by_cases lower : m < key
  · rw [ite_eq_left lower, ite_eq_left (by omega : m ≤ key)]
  · rw [ite_eq_right lower]
    by_cases bounded : m ≤ key
    · have same : m = key := by omega
      subst m
      rw [ite_eq_left (Nat.le_refl _), Nat.sub_self,
        region_reachable_pool_zero_column_integer, ite_eq_right (by omega : vertices - s ≠ 0), Int.mul_zero]
    · rw [ite_eq_right bounded]

theorem standalone_cfg_g3_subtraction_whole_count (bound capacity n key : Nat)
    (prior : Nat → StandaloneCfgBlockDictionary) (positive : 0 < capacity) (frame : n + 1 + capacity ≤ bound)
    (support : ∀ s, 0 < s → s < n + 1 → ∀ cell ∈ prior s, cell.fst ≤ s)
    (counts : ∀ s, 0 < s → s < n + 1 → ∀ m,
      weightedTableLookup (prior s) m = (RegionCoReachPointedAssemblyNumber capacity s m : Int)) :
    weightedTableLookup (standaloneCfgG3SubtractionEntries bound capacity (n + 1) prior) key =
      IntPrefixSum n (fun s => (Binomial n s : Int) *
        IntPrefixSum key (fun m => (RegionCoReachPointedAssemblyNumber capacity (s + 1) m : Int) *
          (RegionReachablePoolAssemblyNumber (capacity + (s + 1)) (n - s) (key - m) : Int))) := by
  rw [weightedTableLookup, standalone_cfg_g3_subtraction_entire_observation, Nat.add_sub_cancel,
    List.range'_eq_map_range, List.map_map, standalone_cfg_prefix_as_range]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s member
  have earlier := List.mem_range.mp member
  dsimp only [Function.comp_def]
  rw [standalone_cfg_g3_actual_items_count_convolution bound capacity (n + 1) (1 + s) key (prior (1 + s))
      positive (by omega) frame (support (1 + s) (by omega) (by omega))
      (counts (1 + s) (by omega) (by omega)),
    co_pointed_block_convolution_nonempty_remainder capacity (1 + s) (n + 1 - (1 + s)) key (by omega),
    show 1 + s - 1 = s by omega, show 1 + s = s + 1 by omega,
    show n + 1 - (s + 1) = n - s by omega]

theorem standalone_cfg_g3_whole_row_count (bound capacity vertices key : Nat)
    (prior : Nat → StandaloneCfgBlockDictionary) (positive : 0 < capacity) (nonempty : 0 < vertices)
    (frame : vertices + capacity ≤ bound)
    (support : ∀ s, 0 < s → s < vertices → ∀ cell ∈ prior s, cell.fst ≤ s)
    (counts : ∀ s, 0 < s → s < vertices → ∀ m,
      weightedTableLookup (prior s) m = (RegionCoReachPointedAssemblyNumber capacity s m : Int)) :
    weightedTableLookup (standaloneCfgG3Row bound capacity vertices prior) key =
      (RegionCoReachPointedAssemblyNumber capacity vertices key : Int) := by
  cases vertices with
  | zero => omega
  | succ n =>
    rw [standalone_cfg_g3_entire_row_lookup,
      standalone_cfg_g3_seed_whole_count bound capacity (n + 1) key positive (by omega) frame,
      standalone_cfg_g3_subtraction_whole_count bound capacity n key prior positive frame support counts]
    exact (region_co_reach_pointed_assembly_number_recurrence capacity n key).symm

end ReducibleFlow.Formal

