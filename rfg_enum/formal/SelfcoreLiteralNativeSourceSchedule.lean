module
public import SelfcoreNativeCallerPopulationBudgets
public import StandaloneValidHeaderSelfcoreMidRawCount
public import StandaloneValidHeaderSelfcoreContextPrefix

@[expose] public section

/-! Lossless actual source context schedule for inner-to-outer native levels.
Terminal rows start the reverse execution, each row uses its PARENT degree,
and the last row uses the actual outer A degree. -/
namespace ReducibleFlow.Formal

noncomputable def selfcoreNativeMSourceRow (level : SelfcoreLiteralMLevel) : List Nat :=
  [(selfcoreLiteralMLevelKey level).1,(selfcoreLiteralMLevelKey level).2.1]

noncomputable def selfcoreNativeChainSourceHistory (levels : List SelfcoreLiteralMLevel)
    (terminalRow : List Nat) : List (List Nat) := levels.reverse.map selfcoreNativeMSourceRow++[terminalRow]

noncomputable def selfcoreNativeChainSourceDegrees (levels : List SelfcoreLiteralMLevel)
    (outerDegree : Nat) : List Nat := outerDegree::levels.reverse.map (fun level => (selfcoreLiteralMLevelKey level).2.2)

noncomputable def selfcoreNativeChainParentAlignedSchedule :
    List SelfcoreLiteralMLevel → List Nat → Nat → List (List Nat × Nat)
  | [],row,outerDegree => [(row,outerDegree)]
  | level::remaining,row,outerDegree =>
    (row,(selfcoreLiteralMLevelKey level).2.2)::selfcoreNativeChainParentAlignedSchedule remaining (selfcoreNativeMSourceRow level) outerDegree

theorem selfcore_native_WHOLE_literal_context_schedule_parent_degrees_exact
    (levels : List SelfcoreLiteralMLevel) (terminalRow : List Nat) (outerDegree : Nat) :
  ((selfcoreNativeChainSourceHistory levels terminalRow).zip (selfcoreNativeChainSourceDegrees levels outerDegree)).reverse=
    selfcoreNativeChainParentAlignedSchedule levels terminalRow outerDegree := by
  induction levels generalizing terminalRow with
  | nil => rfl
  | cons level remaining ih =>
    have rows : selfcoreNativeChainSourceHistory (level::remaining) terminalRow=
      selfcoreNativeChainSourceHistory remaining (selfcoreNativeMSourceRow level)++[terminalRow] := by
      simp only [selfcoreNativeChainSourceHistory,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append]
    have degrees : selfcoreNativeChainSourceDegrees (level::remaining) outerDegree=
      selfcoreNativeChainSourceDegrees remaining outerDegree++[(selfcoreLiteralMLevelKey level).2.2] := by
      simp only [selfcoreNativeChainSourceDegrees,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.cons_append]
    have lengths : (selfcoreNativeChainSourceHistory remaining (selfcoreNativeMSourceRow level)).length=
      (selfcoreNativeChainSourceDegrees remaining outerDegree).length := by
      simp only [selfcoreNativeChainSourceHistory,selfcoreNativeChainSourceDegrees,List.length_append,List.length_map,List.length_reverse,List.length_cons,List.length_nil]
    rw [rows,degrees,List.zip_append lengths,List.reverse_append,ih]
    rfl

theorem selfcore_native_WHOLE_source_schedule_lengths_and_Q_mass
    (levels : List SelfcoreLiteralMLevel) (terminalRow : List Nat) (outerDegree : Nat) :
  (selfcoreNativeChainSourceHistory levels terminalRow).length=levels.length+1 ∧
    (selfcoreNativeChainSourceDegrees levels outerDegree).length=levels.length+1 ∧
    standaloneValidHeaderSelfcoreHistoryQMass (selfcoreNativeChainSourceHistory levels terminalRow)=
      terminalRow.headD 0+(levels.map (fun level => (selfcoreLiteralMLevelKey level).1)).sum := by
  constructor
  · simp only [selfcoreNativeChainSourceHistory,List.length_append,List.length_map,List.length_reverse,List.length_cons,List.length_nil]
  constructor
  · simp only [selfcoreNativeChainSourceDegrees,List.length_cons,List.length_map,List.length_reverse]
  · simp only [standaloneValidHeaderSelfcoreHistoryQMass,selfcoreNativeChainSourceHistory,List.map_append,List.map_map,
      List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,
      selfcoreNativeMSourceRow,List.headD_cons,Function.comp_def]
    rw [List.map_reverse,List.sum_reverse,Nat.add_comm]

theorem selfcore_native_ACTUAL_parent_aligned_previous_child_shot_guard_exact
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (outerDegree optional : Nat) :
  standaloneValidHeaderSelfcoreReverseGuard
      (selfcoreNativeChainParentAlignedSchedule remaining (selfcoreNativeMSourceRow level) outerDegree) optional=
    standaloneValidHeaderSelfcoreReverseGuard (selfcoreLiteralMLevelFrame level::remaining.map selfcoreLiteralMLevelFrame) optional := by
  cases remaining <;> simp [selfcoreNativeChainParentAlignedSchedule,standaloneValidHeaderSelfcoreReverseGuard,
    selfcoreNativeMSourceRow,selfcoreLiteralMLevelFrame,standaloneValidHeaderSelfcoreContextPreviousShot]

theorem selfcore_native_ACTUAL_context_query_complete_parent_schedule
    (levels : List SelfcoreLiteralMLevel) (terminalRow : List Nat) (outerDegree base : Nat)
    (state : StandaloneValidHeaderSelfcoreContextState)
    (owned : StandaloneValidHeaderSelfcoreContextOwned state)
    (unique : StandaloneValidHeaderSelfcoreContextUniqueIds state) :
  let result := standaloneValidHeaderSelfcoreContextQuery (selfcoreNativeChainSourceHistory levels terminalRow)
    (selfcoreNativeChainSourceDegrees levels outerDegree) base state
  StandaloneValidHeaderSelfcoreContextPrefix result.2 base
      (selfcoreNativeChainParentAlignedSchedule levels terminalRow outerDegree).reverse result.1 ∧
    StandaloneValidHeaderSelfcoreContextOwned result.2 ∧ StandaloneValidHeaderSelfcoreContextUniqueIds result.2 := by
  have frames := congrArg List.reverse
    (selfcore_native_WHOLE_literal_context_schedule_parent_degrees_exact levels terminalRow outerDegree)
  simp only [List.reverse_reverse] at frames
  have recovered := standalone_valid_header_selfcore_context_WHOLE_query_prefix_recovery
    (selfcoreNativeChainSourceHistory levels terminalRow) (selfcoreNativeChainSourceDegrees levels outerDegree) base state owned unique
  rw [frames] at recovered
  exact recovered

theorem selfcore_native_COMPLETE_literal_zipped_source_Q_mass_exact
    (levels : List SelfcoreLiteralMLevel) (terminalRow : List Nat) (outerDegree : Nat) :
  standaloneValidHeaderSelfcorePrefixQMass
    ((selfcoreNativeChainSourceHistory levels terminalRow).zip (selfcoreNativeChainSourceDegrees levels outerDegree))=
      terminalRow.headD 0+(levels.map (fun level => (selfcoreLiteralMLevelKey level).1)).sum := by
  have alignedMass : ∀ (levels : List SelfcoreLiteralMLevel) (row : List Nat),
      standaloneValidHeaderSelfcorePrefixQMass (selfcoreNativeChainParentAlignedSchedule levels row outerDegree)=
        row.headD 0+(levels.map (fun level => (selfcoreLiteralMLevelKey level).1)).sum := by
    intro levels
    induction levels with
    | nil => intro row; simp only [selfcoreNativeChainParentAlignedSchedule,standaloneValidHeaderSelfcorePrefixQMass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    | cons level remaining ih =>
      intro row
      change row.headD 0+standaloneValidHeaderSelfcorePrefixQMass
        (selfcoreNativeChainParentAlignedSchedule remaining (selfcoreNativeMSourceRow level) outerDegree)=_
      rw [ih]
      simp only [selfcoreNativeMSourceRow,List.headD_cons,List.map_cons,List.sum_cons]
  have frames := congrArg List.reverse (selfcore_native_WHOLE_literal_context_schedule_parent_degrees_exact levels terminalRow outerDegree)
  simp only [List.reverse_reverse] at frames
  rw [frames]
  change ((selfcoreNativeChainParentAlignedSchedule levels terminalRow outerDegree).reverse.map (fun entry => entry.1.headD 0)).sum=_
  rw [List.map_reverse,List.sum_reverse]
  exact alignedMass levels terminalRow

end ReducibleFlow.Formal

