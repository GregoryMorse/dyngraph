module
public import StandaloneValidHeaderBlocks
public import StandaloneValidHeaderSelectionFrames

@[expose] public section

/-! The actual sparse `.items()` loop has the same entire observation
as the complete native mass loop. The cutoff follows from proved native
support and the actual table's unique, nonzero entries. -/
namespace ReducibleFlow.Formal

theorem standalone_valid_header_dictionary_member {K : Type} [DecidableEq K]
    (table : FiniteWeightedTable K) (unique : (table.map Prod.fst).Nodup)
    (entry : K × Int) (member : entry ∈ table) :
    standaloneCfgDictionaryRead table entry.fst = entry.snd := by
  induction table with
  | nil => cases member
  | cons head tail ih =>
    obtain ⟨fresh, remaining⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with same | later
    · subst entry
      simp only [standaloneCfgDictionaryRead, ite_true]
    · have different : head.fst ≠ entry.fst := fun equal =>
        fresh (List.mem_map.mpr ⟨entry, later, equal.symm⟩)
      rw [standaloneCfgDictionaryRead, ite_eq_right different]
      exact ih remaining later

theorem standalone_valid_header_block_row_mass_bound (weights : List Nat)
    (entry : Nat × Int) (member : entry ∈ standaloneValidHeaderBlockRow weights) :
    entry.fst ≤ weights.sum := by
  have actual := standalone_valid_header_dictionary_member _
    (standalone_valid_header_block_row_unique weights) entry member
  rw [standalone_valid_header_block_row_actual_getter] at actual
  apply Nat.le_of_not_gt
  intro above
  have zero := compact_mass_block_kernel_above_total weights entry.fst above
  rw [← executable_mass_block_kernel_exact] at zero
  exact standalone_valid_header_block_row_nonzero weights entry member (actual.symm.trans zero)

theorem standalone_valid_header_block_entire_mass_loop (weights : List Nat)
    (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderBlockRow weights) observe =
      ((List.finRange (weights.sum + 1)).map (fun mass =>
        compactMassBlockKernel weights mass.val * observe mass.val)).sum := by
  rw [weighted_table_supported_observation _ (List.range (weights.sum + 1))
    (List.nodup_range) (fun entry member => List.mem_range.mpr
      (Nat.lt_succ_of_le (standalone_valid_header_block_row_mass_bound weights entry member)))]
  have masks : (List.range (weights.sum + 1)).map
      (fun mass => weightedTableLookup (standaloneValidHeaderBlockRow weights) mass * observe mass) =
      (List.range (weights.sum + 1)).map
        (fun mass => compactMassBlockKernel weights mass * observe mass) := by
    apply List.map_congr_left
    intro mass _
    rw [standalone_valid_header_block_row_every_key, executable_mass_block_kernel_exact]
  rw [masks, standalone_valid_header_range_map]

theorem standalone_valid_header_root_block_kernel_above (root : Nat) (weights : List Nat)
    (mass : Nat) (above : root + weights.sum < mass) :
    compactProtectedMassBlockKernel root weights mass = 0 := by
  unfold compactProtectedMassBlockKernel
  rw [← standalone_valid_header_subs_exact]
  have terms : (standaloneValidHeaderSubs weights).map (fun choice =>
      (choice.snd : Int) * (if root + (sortedMassList choice.fst).sum = mass then
        compactProtectedMassBlockFactor root weights.length (sortedMassList choice.fst) else 0)) =
      (standaloneValidHeaderSubs weights).map (fun _ => (0 : Int)) := by
    apply List.map_congr_left
    intro choice member
    have bounded := standalone_valid_header_choice_mass_bound weights choice member
    rw [sorted_mass_list_total, ite_eq_right (by omega), Int.mul_zero]
  rw [terms, sum_map_zero_integer]

theorem standalone_valid_header_root_block_row_mass_bound (root : Nat) (weights : List Nat)
    (entry : Nat × Int) (member : entry ∈ standaloneValidHeaderRootBlockRow root weights) :
    entry.fst ≤ root + weights.sum := by
  have actual := standalone_valid_header_dictionary_member _
    (standalone_valid_header_root_block_row_unique root weights) entry member
  rw [standalone_valid_header_root_block_row_actual_getter,
    executable_protected_mass_block_kernel_exact] at actual
  apply Nat.le_of_not_gt
  intro above
  have zero := standalone_valid_header_root_block_kernel_above root weights entry.fst above
  exact standalone_valid_header_root_block_row_nonzero root weights entry member (actual.symm.trans zero)

theorem standalone_valid_header_root_block_entire_mass_loop (root : Nat) (weights : List Nat)
    (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderRootBlockRow root weights) observe =
      ((List.finRange (root + weights.sum + 1)).map (fun mass =>
        compactProtectedMassBlockKernel root weights mass.val * observe mass.val)).sum := by
  rw [weighted_table_supported_observation _ (List.range (root + weights.sum + 1))
    (List.nodup_range) (fun entry member => List.mem_range.mpr
      (Nat.lt_succ_of_le (standalone_valid_header_root_block_row_mass_bound root weights entry member)))]
  have masks : (List.range (root + weights.sum + 1)).map
      (fun mass => weightedTableLookup (standaloneValidHeaderRootBlockRow root weights) mass * observe mass) =
      (List.range (root + weights.sum + 1)).map
        (fun mass => compactProtectedMassBlockKernel root weights mass * observe mass) := by
    apply List.map_congr_left
    intro mass _
    rw [standalone_valid_header_root_block_row_every_key, executable_protected_mass_block_kernel_exact]
  rw [masks, standalone_valid_header_range_map]

end ReducibleFlow.Formal

