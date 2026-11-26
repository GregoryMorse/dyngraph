module
public import StandaloneLabeledCfgG2Cache
public import FiniteWeightedObservationExt

@[expose] public section

/-! Full scalar support of the actual G2 dictionary, including every
signed/cancelled cell and the special zero-row key. This is the support
needed to regroup actual .items() into the complete count convolution. -/
namespace ReducibleFlow.Formal

theorem standalone_cfg_dictionary_write_support (entry : Nat × Int)
    (table : StandaloneCfgBlockDictionary) (allowed : Nat → Prop)
    (added : allowed entry.fst) (old : ∀ cell ∈ table, allowed cell.fst) :
    ∀ cell ∈ standaloneCfgDictionaryWrite entry table, allowed cell.fst := by
  intro cell member
  have key : cell.fst ∈ (standaloneCfgDictionaryWrite entry table).map Prod.fst := List.mem_map.mpr ⟨cell, member, rfl⟩
  rw [standalone_cfg_dictionary_write_keys] at key
  obtain ⟨inserted, present, same⟩ := List.mem_map.mp key
  exact same ▸ weighted_table_insert_preserves_key_property entry table allowed added old inserted present

theorem standalone_cfg_dictionary_subtraction_loop_support (entries table : StandaloneCfgBlockDictionary)
    (allowed : Nat → Prop) (new : ∀ cell ∈ entries, allowed cell.fst)
    (old : ∀ cell ∈ table, allowed cell.fst) :
    ∀ cell ∈ entries.foldl (fun out entry => standaloneCfgDictionaryWrite
      (entry.fst, standaloneCfgDictionaryRead out entry.fst - entry.snd) out) table, allowed cell.fst := by
  induction entries generalizing table with
  | nil => exact old
  | cons head tail ih =>
    rw [List.foldl_cons]
    exact ih _ (fun cell member => new cell (List.mem_cons.mpr (Or.inr member)))
      (standalone_cfg_dictionary_write_support _ table allowed (new head List.mem_cons_self) old)

theorem standalone_cfg_g2_seed_full_support (bound vertices : Nat) :
    ∀ cell ∈ standaloneCfgG2SeedEntries bound vertices, 0 < cell.fst ∧ cell.fst ≤ vertices := by
  intro cell member
  obtain ⟨blocks, present, rfl⟩ := List.mem_map.mp member
  have within := List.mem_range'.mp (List.mem_filter.mp present).1
  exact ⟨by omega, by omega⟩

theorem standalone_cfg_g2_subtraction_full_support (bound vertices : Nat)
    (prior : Nat → StandaloneCfgBlockDictionary)
    (supported : ∀ s, s < vertices → ∀ cell ∈ prior s, cell.fst ≤ s) :
    ∀ cell ∈ standaloneCfgG2SubtractionEntries bound vertices prior,
      0 < cell.fst ∧ cell.fst ≤ vertices := by
  intro cell member
  obtain ⟨s, outer, middle⟩ := List.mem_flatMap.mp member
  obtain ⟨co, previous, branch⟩ := List.mem_flatMap.mp middle
  have earlier := List.mem_range.mp outer
  have coBound := supported s earlier co previous
  by_cases zero : co.snd = 0
  · rw [ite_eq_left zero] at branch; cases branch
  · rw [ite_eq_right zero] at branch
    obtain ⟨blocks, restRange, same⟩ := List.mem_filterMap.mp branch
    have restBound := List.mem_range'.mp restRange
    dsimp only at same
    by_cases absent : standaloneCfgG2Reachable bound (vertices - s) blocks (1 + s) = 0
    · rw [ite_eq_left absent] at same; contradiction
    · rw [ite_eq_right absent] at same
      have equal := Option.some.inj same
      subst cell
      exact ⟨by omega, by omega⟩

theorem standalone_cfg_g2_row_full_support (bound vertices : Nat)
    (prior : Nat → StandaloneCfgBlockDictionary)
    (supported : ∀ s, s < vertices → ∀ cell ∈ prior s, cell.fst ≤ s) :
    ∀ cell ∈ standaloneCfgG2Row bound vertices prior, 0 < cell.fst ∧ cell.fst ≤ vertices := by
  rw [standalone_cfg_g2_whole_literal_subtraction_loop, standalone_cfg_g2_seed_complete_written_row]
  exact standalone_cfg_dictionary_subtraction_loop_support
    (standaloneCfgG2SubtractionEntries bound vertices prior) (standaloneCfgG2SeedEntries bound vertices)
    (fun key => 0 < key ∧ key ≤ vertices)
    (standalone_cfg_g2_subtraction_full_support bound vertices prior supported)
    (standalone_cfg_g2_seed_full_support bound vertices)

theorem standalone_cfg_g2_cache_full_support (bound steps row : Nat) :
    ∀ cell ∈ (standaloneCfgG2Cache bound steps row).getD [], cell.fst ≤ row := by
  induction steps generalizing row with
  | zero =>
    unfold standaloneCfgG2Cache standaloneCfgG2Initial
    by_cases empty : row = 0
    · subst row
      rw [ite_eq_left rfl]
      intro cell member
      exact List.mem_singleton.mp member ▸ Nat.le_refl 0
    · rw [ite_eq_right empty]
      intro cell member; cases member
  | succ steps ih =>
    rw [standaloneCfgG2Cache]
    by_cases new : row = steps + 1
    · subst row
      rw [standalone_cfg_g2_store_written_row]
      intro cell member
      exact (standalone_cfg_g2_row_full_support bound (steps + 1) _
        (fun s _ => ih s) cell member).2
    · rw [standalone_cfg_g2_store_other_row bound (steps + 1) row _ new]
      exact ih row

theorem standalone_cfg_g2_actual_items_complete_observation (bound steps row : Nat) (observe : Nat → Int) :
    weightedTableObservation ((standaloneCfgG2Cache bound steps row).getD []) observe =
      ((List.range (row + 1)).map (fun key =>
        weightedTableLookup ((standaloneCfgG2Cache bound steps row).getD []) key * observe key)).sum :=
  weighted_table_supported_observation _ _ List.nodup_range
    (fun cell member => List.mem_range.mpr (by
      have bounded := standalone_cfg_g2_cache_full_support bound steps row cell member; omega)) observe

end ReducibleFlow.Formal

