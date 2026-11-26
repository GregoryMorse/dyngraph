module

public import LNF.Reducible.SourceCallerDefaultFieldHistory

public section

/-! Literal dictionary type preservation through LNF/caller operations.
    Contents may change, and virtual-root None VALUES remain permitted.
    These are actual transition projections, not an AFTER typing certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem existingObjectFrame_dictionaryType {before after : Heap} {dictionary : Nat}
    (typed : ∃ entries order, before dictionary = some (.dictionary entries order))
    (frame : ExistingObjectFrame before after) : ∃ entries order, after dictionary = some (.dictionary entries order) := by
  obtain ⟨entries,order,read⟩ := typed
  exact ⟨entries,order,(frame _ _ read).trans read⟩

theorem sourceCallerEdgeRun_dictionaryType {before after : OwnedHeap} {dictionary succ pred : Nat} {source target : Int} {method : NativeGraphSetMethod}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceCallerEdgeRun method succ pred source target before after) : ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  obtain ⟨entries,order,read⟩ := typed
  exact ⟨entries,order,(sourceCallerEdgeRun_nonSetFrame run _ _ read trivial).trans read⟩

theorem sourceLnfEffectHistory_dictionaryType {before after : OwnedHeap} {dictionary : Nat}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceLnfEffectHistory before after) : ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  induction run with
  | done => exact typed
  | allocate head tail ih => exact ih (dictionaryType_allocate typed head)
  | dictionary head tail ih => exact ih (dictionaryType_dictionaryMutation typed (dictionaryWrite_dictionaryMutation head))
  | array head tail ih => exact ih (dictionaryType_arrayMutation typed head)
  | set head tail ih => exact ih (dictionaryType_setMutation typed head)

theorem sourceLnfMaintainedWriteHistory_dictionaryType {before after : OwnedHeap} {dictionary : Nat} {layout : SourceLnfStateLayout}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceLnfMaintainedWriteHistory layout before after) : ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  induction run with
  | done => exact typed
  | step head tail ih =>
    cases head with
    | count write => exact ih (dictionaryType_arrayMutation typed (arraySet_mutation write))
    | header write => exact ih (dictionaryType_dictionaryMutation typed (dictionaryWrite_dictionaryMutation write))
    | kind write => exact ih (dictionaryType_dictionaryMutation typed (dictionaryWrite_dictionaryMutation write))
    | deleteHeader erase => exact ih (dictionaryType_dictionaryMutation typed (dictionaryDelete_mutation erase))
    | deleteKind erase => exact ih (dictionaryType_dictionaryMutation typed (dictionaryDelete_mutation erase))

theorem sourceLnfInsertionFinishRun_dictionaryType {before after : OwnedHeap} {dictionary : Nat} {layout : SourceLnfStateLayout} {capture : SourceLnfClosureCapture}
    {node : Int} {mode : Bool} {decision : SourceLnfInsertionDecision} {outcome : SourceLnfInsertionOutcome}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceLnfInsertionFinishRun capture layout node mode decision before after outcome) : ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | selfProbe => exact typed
  | selfApply run => exact sourceLnfMaintainedWriteHistory_dictionaryType typed (sourceLnfInsertionSelfApplyRun_history run)
  | acceptProbe => exact typed
  | acceptApply run => exact sourceLnfMaintainedWriteHistory_dictionaryType typed (sourceLnfCommitOverlayRun_history run)
  | rejectProbe => exact typed
  | rejectError => exact typed

theorem sourceLnfInsertionCallbackRun_dictionaryType {before after : OwnedHeap} {dictionary children reverse succ : Nat} {layout : SourceLnfStateLayout} {capture : SourceLnfClosureCapture}
    {source target : Int} {mode : Bool} {outcome : SourceLnfInsertionOutcome}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred)
    (memory : SourceLnfStateMemory before layout)
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceLnfInsertionCallbackRun capture layout source target mode before after outcome) : ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  obtain ⟨middle,decision,finish,current,lnf,fields,outside,objects⟩ := sourceLnfInsertionCallbackRun_precommit storage memory run
  exact sourceLnfInsertionFinishRun_dictionaryType (existingObjectFrame_dictionaryType typed objects) finish

theorem sourceLnfDeletionEntryRun_dictionaryType {before after : OwnedHeap} {dictionary cache : Nat} {layout : SourceLnfStateLayout} {capture : SourceLnfClosureCapture} {moved : Value}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceLnfDeletionEntryRun layout capture moved cache before after) : ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | none movedRead allocate => exact dictionaryType_allocate typed allocate
  | commit allocate movedRead make repair write =>
    have current := sourceLnfEffectHistory_dictionaryType typed (.allocate allocate
      (sourceLnfEffectHistory_trans (sourceLnfMake_effectHistory make) (sourceLnfRehang_effectHistory repair)))
    exact sourceLnfMaintainedWriteHistory_dictionaryType current (sourceLnfCommitOverlayRun_history write)

theorem sourceLnfDeletionDispatchRun_dictionaryType {before after : OwnedHeap} {dictionary cache : Nat} {layout : SourceLnfStateLayout} {capture : SourceLnfClosureCapture}
    {source target : Int} {forward : Bool}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceLnfDeletionDispatchRun capture layout cache source target forward before after) : ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | self same run => exact sourceLnfMaintainedWriteHistory_dictionaryType typed (sourceLnfDeletionSelfRun_history run)
  | trivial => exact typed
  | outer => exact typed
  | selectedNone different trivialGuard outerGuard select => exact sourceLnfEffectHistory_dictionaryType typed (sourceLnfDeletionSelectionRun_effects select)
  | selectedSome different trivialGuard outerGuard select tail =>
    exact sourceLnfEffectHistory_dictionaryType typed (sourceLnfEffectHistory_trans (sourceLnfDeletionSelectionRun_effects select) (sourceLnfDeletionTailRun_effects tail))

theorem sourceLnfDeletionCallbackRun_dictionaryType {before after : OwnedHeap} {dictionary : Nat} {layout : SourceLnfStateLayout} {capture : SourceLnfClosureCapture}
    {source target : Int} {forward : Bool} {moved : Value} {outcome : SourceLnfDeletionOutcome}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceLnfDeletionCallbackRun capture layout source target forward moved before after outcome) : ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | returned entry dispatch => exact sourceLnfDeletionDispatchRun_dictionaryType (sourceLnfDeletionEntryRun_dictionaryType typed entry) dispatch
  | rejected run => exact sourceLnfEffectHistory_dictionaryType typed (sourceLnfDeletionReject_effectHistory run)

end LNF.Reducible.DfsD3
