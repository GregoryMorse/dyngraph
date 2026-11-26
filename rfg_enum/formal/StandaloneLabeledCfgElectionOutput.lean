module
public import StandaloneLabeledCfgExports
public import OeisSourceElectionCountExports

@[expose] public section

/-! The ACTUAL fourth T output of reducible_labeled_system. Its reads
occur after each n's reachable loops, while the entire D core is unchanged.
Every positive row and literal selector is tied to the existing A397965 count. -/
namespace ReducibleFlow.Formal

def standaloneCfgAfterOutputSize (bound size : Nat) : StandaloneCfgValues :=
  executeCachedExpressions standaloneCfgExpression (standaloneCfgOutputCells size)
    (executeCachedExpressions standaloneCfgExpression (standaloneCfgCoreCells bound) standaloneCfgInitial)

theorem standalone_cfg_output_never_writes_D (size n blocks : Nat) :
    LabeledTableAddress.acyclic n blocks ∉ standaloneCfgOutputCells size := by
  rw [standalone_cfg_output_cells_member]
  exact False.elim

theorem standalone_cfg_execute_append (first second : List LabeledTableAddress) (values : StandaloneCfgValues) :
    executeCachedExpressions standaloneCfgExpression (first ++ second) values =
      executeCachedExpressions standaloneCfgExpression second
        (executeCachedExpressions standaloneCfgExpression first values) := by
  induction first generalizing values with
  | nil => rfl
  | cons head tail ih => exact ih _

theorem standalone_cfg_D_exact_at_every_output_size (bound size n blocks : Nat) :
    standaloneCfgAfterOutputSize bound size (.acyclic n blocks) = standaloneCfgProgramState bound (.acyclic n blocks) := by
  unfold standaloneCfgAfterOutputSize standaloneCfgProgramState
  rw [standalone_cfg_execute_append]
  rw [standalone_cfg_execute_unwritten _ _ _ (standalone_cfg_output_never_writes_D size n blocks),
    standalone_cfg_execute_unwritten _ _ _ (standalone_cfg_output_never_writes_D bound n blocks)]

def standaloneCfgTSource (bound : Nat) : List Int :=
  (List.range bound).map (fun i => ((List.range' 1 (i + 1)).map (fun blocks =>
    standaloneCfgAfterOutputSize bound (i + 1) (.acyclic (i + 1) blocks))).sum)

theorem standalone_cfg_T_actual_positive_sum (bound n : Nat) (bounded : n + 1 ≤ bound) :
    ((List.range' 1 (n + 1)).map (fun blocks => standaloneCfgAfterOutputSize bound (n + 1) (.acyclic (n + 1) blocks))).sum =
      (A397965EntryNumber (n + 1) : Int) := by
  refine Eq.trans (congrArg List.sum (List.map_congr_left (fun blocks member => ?_)))
    (a397965_cached_positive_sum bound n bounded)
  have within : blocks ≤ bound := by
    have bounds := List.mem_range'.mp member
    omega
  rw [standalone_cfg_D_exact_at_every_output_size,
    standalone_cfg_program_state_exact bound (.acyclic (n + 1) blocks) ⟨bounded, within⟩,
    labeled_table_cache_exact bound (by omega) (.acyclic (n + 1) blocks) ⟨bounded, within⟩]

theorem standalone_cfg_T_source_complete (bound : Nat) :
    standaloneCfgTSource bound = (List.range bound).map (fun i => (A397965EntryNumber (i + 1) : Int)) := by
  unfold standaloneCfgTSource
  apply List.map_congr_left
  intro i member
  exact standalone_cfg_T_actual_positive_sum bound i (by have within := List.mem_range.mp member; omega)

def standaloneCfgT (bound : Nat) : List Nat := (standaloneCfgTSource bound).map Int.toNat

theorem standalone_cfg_T_complete (bound : Nat) :
    standaloneCfgT bound = (List.range bound).map (fun i => A397965EntryNumber (i + 1)) := by
  rw [standaloneCfgT, standalone_cfg_T_source_complete]
  simp only [List.map_map, Function.comp_def, Int.toNat_natCast]

theorem standalone_cfg_T_length (bound : Nat) : (standaloneCfgT bound).length = bound := by
  rw [standalone_cfg_T_complete, List.length_map, List.length_range]

theorem standalone_cfg_T_every_getter (bound i : Nat) (bounded : i < bound) :
    (standaloneCfgT bound).getD i 0 = A397965EntryNumber (i + 1) := by
  rw [← List.getElem_eq_getD (h := by rw [standalone_cfg_T_length]; exact bounded),
    ]
  simp only [standalone_cfg_T_complete, List.getElem_map, List.getElem_range]

theorem standalone_cfg_T_empty : standaloneCfgT 0 = [] := rfl

def standaloneCfgElectionSequenceTerms (bound : Nat) (name : String) : Option (List Nat) :=
  if name = "labeled_reducible_elections" then some (standaloneCfgT bound) else none

theorem standalone_cfg_T_literal_name (bound : Nat) :
    standaloneCfgElectionSequenceTerms bound "labeled_reducible_elections" =
      some ((List.range bound).map (fun i => A397965EntryNumber (i + 1))) := by
  rw [standaloneCfgElectionSequenceTerms, ite_eq_left rfl, standalone_cfg_T_complete]

end ReducibleFlow.Formal

