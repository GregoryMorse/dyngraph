module
public import StandaloneLabeledCfgG2Support
public import CoReachSinkAssemblyRecurrence

@[expose] public section

/-! Whole signed observations of the actual guarded G2 seed and
subtraction trace. Neither guards nor sparse .items() omit contributions. -/
namespace ReducibleFlow.Formal

universe u

theorem standalone_cfg_g2_flatmap_observation {A : Type u} (input : List A)
    (branch : A → StandaloneCfgBlockDictionary) (observe : Nat → Int) :
    weightedTableObservation (input.flatMap branch) observe =
      (input.map (fun item => weightedTableObservation (branch item) observe)).sum := by
  induction input with
  | nil => rfl
  | cons head tail ih =>
    rw [List.flatMap_cons, weighted_table_observation_append, ih]
    rfl

theorem standalone_cfg_g2_guarded_rest_observation (bound vertices coVertices : Nat)
    (co : Nat × Int) (blocks : List Nat) (observe : Nat → Int) :
    weightedTableObservation (blocks.filterMap (fun restBlocks =>
      let rest := standaloneCfgG2Reachable bound (vertices - coVertices) restBlocks (1 + coVertices)
      if rest = 0 then none else some (co.fst + restBlocks, (Binomial vertices coVertices : Int) * co.snd * rest))) observe =
      (blocks.map (fun restBlocks => (Binomial vertices coVertices : Int) * co.snd *
        standaloneCfgG2Reachable bound (vertices - coVertices) restBlocks (1 + coVertices) * observe (co.fst + restBlocks))).sum := by
  induction blocks with
  | nil => rfl
  | cons head tail ih =>
    rw [List.filterMap_cons]
    dsimp only
    by_cases zero : standaloneCfgG2Reachable bound (vertices - coVertices) head (1 + coVertices) = 0
    · rw [ite_eq_left zero]
      simp only [List.map_cons, List.sum_cons, zero, Int.mul_zero, Int.zero_mul, Int.zero_add]
      exact ih
    · rw [ite_eq_right zero]
      change (Binomial vertices coVertices : Int) * co.snd *
        standaloneCfgG2Reachable bound (vertices - coVertices) head (1 + coVertices) * observe (co.fst + head) +
        weightedTableObservation _ observe = _
      rw [ih]
      rfl

theorem standalone_cfg_g2_subtraction_entire_observation (bound vertices : Nat)
    (prior : Nat → StandaloneCfgBlockDictionary) (observe : Nat → Int) :
    weightedTableObservation (standaloneCfgG2SubtractionEntries bound vertices prior) observe =
      ((List.range vertices).map (fun s => (Binomial vertices s : Int) *
        weightedTableObservation (prior s) (fun m =>
          ((List.range' 1 (vertices - s)).map (fun blocks =>
            standaloneCfgG2Reachable bound (vertices - s) blocks (1 + s) * observe (m + blocks))).sum))).sum := by
  unfold standaloneCfgG2SubtractionEntries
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
    change weightedTableObservation ((List.range' 1 (vertices - s)).filterMap (fun restBlocks =>
      let rest := standaloneCfgG2Reachable bound (vertices - s) restBlocks (1 + s)
      if rest = 0 then none else some (co.fst + restBlocks, (Binomial vertices s : Int) * co.snd * rest))) observe = _
    rw [standalone_cfg_g2_guarded_rest_observation,
      ← sum_map_mul_left_integer, ← sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro blocks _
    simp only [Int.mul_assoc]

theorem standalone_cfg_g2_seed_unguarded_lookup (bound vertices key : Nat) :
    weightedTableLookup (standaloneCfgG2SeedEntries bound vertices) key =
      ((List.range' 1 vertices).map (fun blocks =>
        (standaloneCfgG2Reachable bound vertices blocks 1 <<< vertices) * (if blocks = key then 1 else 0))).sum := by
  unfold weightedTableLookup weightedTableObservation standaloneCfgG2SeedEntries
  rw [List.map_map, filtered_weighted_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro blocks _
  dsimp only [Function.comp_def]
  by_cases present : standaloneCfgG2Reachable bound vertices blocks 1 ≠ 0
  · rw [ite_eq_left present]
  · rw [ite_eq_right present, standalone_cfg_g2_seed_shift_literal,
      (show standaloneCfgG2Reachable bound vertices blocks 1 = 0 from Classical.byContradiction present),
      Int.zero_mul, Int.zero_mul]

theorem standalone_cfg_g2_seed_every_lookup (bound vertices key : Nat) :
    weightedTableLookup (standaloneCfgG2SeedEntries bound vertices) key =
      if key ∈ List.range' 1 vertices then standaloneCfgG2Reachable bound vertices key 1 <<< vertices else 0 := by
  rw [standalone_cfg_g2_seed_unguarded_lookup]
  by_cases present : key ∈ List.range' 1 vertices
  · rw [ite_eq_left present]
    have terms : (List.range' 1 vertices).map (fun blocks =>
        (standaloneCfgG2Reachable bound vertices blocks 1 <<< vertices) * (if blocks = key then 1 else 0)) =
        (List.range' 1 vertices).map (fun blocks => if blocks = key then
          standaloneCfgG2Reachable bound vertices key 1 <<< vertices else 0) := by
      apply List.map_congr_left
      intro blocks _
      by_cases same : blocks = key
      · subst blocks; rw [ite_eq_left rfl, ite_eq_left rfl, Int.mul_one]
      · rw [ite_eq_right same, ite_eq_right same, Int.mul_zero]
    rw [terms]
    have unique : (List.range' 1 vertices).Nodup := by
      rw [List.range'_eq_map_range]
      exact nodup_map_on List.nodup_range (fun _ _ _ _ same => by omega)
    exact sum_map_single_integer unique key present _
  · rw [ite_eq_right present]
    have zero : (List.range' 1 vertices).map (fun blocks =>
        (standaloneCfgG2Reachable bound vertices blocks 1 <<< vertices) * (if blocks = key then 1 else 0)) =
        (List.range' 1 vertices).map (fun _ => 0) := by
      apply List.map_congr_left
      intro blocks member
      have other : blocks ≠ key := fun same => present (same ▸ member)
      rw [ite_eq_right other, Int.mul_zero]
    rw [zero, sum_map_zero_integer]

theorem standalone_cfg_g2_seed_whole_count (bound vertices key : Nat)
    (nonempty : 0 < vertices) (frame : vertices + 1 ≤ bound) :
    weightedTableLookup (standaloneCfgG2SeedEntries bound vertices) key =
      (2 ^ vertices : Nat) * (RegionReachablePoolAssemblyNumber 1 vertices key : Int) := by
  rw [standalone_cfg_g2_seed_every_lookup]
  by_cases present : key ∈ List.range' 1 vertices
  · have within := List.mem_range'.mp present
    rw [ite_eq_left present, standalone_cfg_g2_seed_shift_literal,
      standalone_cfg_g2_actual_A_count bound vertices key 1 (by omega) frame (by omega), Int.mul_comm]
  · rw [ite_eq_right present]
    by_cases zero : key = 0
    · subst key
      rw [region_reachable_pool_zero_column_integer, ite_eq_right (by omega : vertices ≠ 0), Int.mul_zero]
    · have above : vertices < key := by
        have excluded : ¬ key ≤ vertices := by
          intro inside
          exact present (List.mem_range'.mpr ⟨key - 1, by omega, by omega⟩)
        omega
      rw [region_reachable_pool_number_above_size 1 vertices key above, Int.natCast_zero, Int.mul_zero]

end ReducibleFlow.Formal

