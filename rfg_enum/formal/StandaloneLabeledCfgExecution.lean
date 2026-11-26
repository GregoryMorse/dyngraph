module
public import StandaloneLabeledCfgDependencies
public import OeisLabeledCfgExports

@[expose] public section

/-! Global execution of the actual standalone primary schedule. The count
model is reached by the proved ordering, lookup and bootstrap premises. -/
namespace ReducibleFlow.Formal

/-- Remaining cells after c[m] is assigned, immediately before extend_tables(m). -/
def standaloneCfgAfterContent (bound m : Nat) : List LabeledTableAddress :=
  (List.range m).flatMap (fun i => [.blocks m (i + 1), .acyclic m (i + 1)]) ++
    (List.range (bound - m)).flatMap (fun i => standaloneCfgCoreRow (m + i + 1)) ++
    standaloneCfgOutputCells bound

theorem standalone_cfg_execute_unwritten (cells : List LabeledTableAddress)
    (values : StandaloneCfgValues) (address : LabeledTableAddress) (missing : address ∉ cells) :
    executeCachedExpressions standaloneCfgExpression cells values address = values address := by
  induction cells generalizing values with
  | nil => rfl
  | cons target rest ih =>
    have other : address ≠ target := fun same => missing (List.mem_cons.mpr (Or.inl same))
    have tail : address ∉ rest := fun member => missing (List.mem_cons.mpr (Or.inr member))
    change executeCachedExpressions standaloneCfgExpression rest
      (cachedStore values target ((standaloneCfgExpression target).eval values)) address = _
    rw [ih _ tail]
    exact ite_eq_right other

theorem standalone_cfg_content_suffix_unwritten (bound m : Nat) :
    LabeledTableAddress.strong m ∉ standaloneCfgAfterContent bound m := by
  intro member
  simp only [standaloneCfgAfterContent, List.mem_append, List.mem_flatMap] at member
  rcases member with (⟨i, _, impossible⟩ | ⟨i, _, later⟩) | output
  · simp at impossible
  · simp [standaloneCfgCoreRow, List.mem_flatMap] at later
    omega
  · rw [standalone_cfg_output_cells_member] at output
    exact output

/-- The copied c[m] value is identical to the inlined W getter throughout
the remaining actual loops. This holds for arbitrary stored values. -/
theorem standalone_cfg_stored_content_persists (bound m : Nat) (values : StandaloneCfgValues) :
    (standaloneCfgContent m).eval
      (executeCachedExpressions standaloneCfgExpression (standaloneCfgAfterContent bound m) values) =
      if m = 1 then 1 else (m : Int) * values (.strong m) := by
  simp only [standaloneCfgContent]
  split
  · rfl
  · change (m : Int) * executeCachedExpressions standaloneCfgExpression
      (standaloneCfgAfterContent bound m) values (.strong m) = _
    rw [standalone_cfg_execute_unwritten _ _ _ (standalone_cfg_content_suffix_unwritten bound m)]

theorem standalone_cfg_program_state_exact (bound : Nat) (address : LabeledTableAddress)
    (within : StandaloneCfgWithin bound address) :
    standaloneCfgProgramState bound address = labeledTableValue address :=
  cached_program_sorted_correct (StandaloneCfgWithin bound) (standaloneCfgRank bound)
    standaloneCfgExpression labeledTableValue
    (standaloneCfgCoreCells bound ++ standaloneCfgOutputCells bound) standaloneCfgInitial
    (standalone_cfg_cells_within bound) (standalone_cfg_actual_schedule_ordered bound)
    (standalone_cfg_cells_expression_model bound) (standalone_cfg_actual_dependencies bound)
    (standalone_cfg_initial_unwritten bound) address within

theorem standalone_cfg_rooted_entry (bound n : Nat) (bounded : n + 1 ≤ bound) :
    standaloneCfgProgramState bound (.rooted (n + 1)) = (A398465EntryNumber (n + 1) : Int) := by
  rw [standalone_cfg_program_state_exact bound (.rooted (n + 1)) bounded]
  change (simpleLabeledCount (finListing (n + 1)) (RootedReducible ⟨0, Nat.zero_lt_succ n⟩) : Int) = _
  exact congrArg (fun count : Nat => (count : Int))
    (oeis_rooted_cfg_original_count (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩).symm

theorem standalone_cfg_source_entry (bound n : Nat) (bounded : n + 1 ≤ bound) :
    standaloneCfgProgramState bound (.source (n + 1)) = (A394955EntryNumber (n + 1) : Int) := by
  rw [standalone_cfg_program_state_exact bound (.source (n + 1)) bounded]
  change (simpleLabeledCount (finListing (n + 1)) (RootedSource ⟨0, Nat.zero_lt_succ n⟩) : Int) = _
  exact congrArg (fun count : Nat => (count : Int))
    (oeis_source_cfg_original_count (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩).symm

theorem standalone_cfg_strong_entry (bound n : Nat) (bounded : n + 1 ≤ bound) :
    standaloneCfgProgramState bound (.strong (n + 1)) = (A397470EntryNumber (n + 1) : Int) := by
  rw [standalone_cfg_program_state_exact bound (.strong (n + 1)) bounded]
  change (StrongRootNumber (n + 1) : Int) = _
  exact congrArg (fun count : Nat => (count : Int))
    (oeis_strong_cfg_original_count (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩).symm

theorem standalone_cfg_complete_primary (bound : Nat) :
    standaloneCfgPrimaryProgram bound =
      ((List.range bound).map (fun i => (A398465EntryNumber (i + 1) : Int)),
        ((List.range bound).map (fun i => (A394955EntryNumber (i + 1) : Int)),
          (List.range bound).map (fun i => (A397470EntryNumber (i + 1) : Int)))) := by
  unfold standaloneCfgPrimaryProgram
  apply Prod.ext
  · apply List.map_congr_left
    intro i member
    exact standalone_cfg_rooted_entry bound i (by have h := List.mem_range.mp member; omega)
  · apply Prod.ext
    · apply List.map_congr_left
      intro i member
      exact standalone_cfg_source_entry bound i (by have h := List.mem_range.mp member; omega)
    · apply List.map_congr_left
      intro i member
      exact standalone_cfg_strong_entry bound i (by have h := List.mem_range.mp member; omega)

end ReducibleFlow.Formal

