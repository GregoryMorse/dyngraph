module

public import LNF.Reducible.SourceUfRowEntryFrames

public section

/-! Capture -> actual finite find/ordered-union -> literal old-row restore.
    Saved-object protection, target type and dictionary separation are derived,
    not rollback postconditions supplied by the caller. Other probe phases and
    intervening restore statements remain separate obligations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfCapture_operations_restoreChildRows {before captured probe after : OwnedHeap}
    {self : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved}
    {links : List UfSavedLink} {data : UfInsertionPayload} {rows : List UfSavedRow}
    (reads : UfInsertionPayloadReads before.heap targets data)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (selection : ∀ row, row ∈ rows →
      readSubscript captured.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.children row.key = some row.values)
    (complete : ∀ key, data.childRefs key ≠ none → key ∈ data.childOrder)
    (operations : SourceUfOperationsRun captured probe)
    (restore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children rows probe after) :
    after.heap targets.children = before.heap targets.children ∧
    (∀ key address, data.childRefs key = some (.reference address) → after.heap address = before.heap address) := by
  have frames := sourceUfInsertionRestore_rowEntryFrames reads capture operations
  have separate := sourceUfInsertionCapture_rowDictionariesSeparate reads capture
  exact sourceUfInsertionRestore_capturedChildRows reads capture selection frames.1
    (frames.2.2.2.2.1 rows selection) (frames.2.2.1.trans reads.children)
    separate.1 complete restore

theorem sourceUfCapture_operations_restoreIntervalRows {before captured probe after : OwnedHeap}
    {self : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved}
    {links : List UfSavedLink} {data : UfInsertionPayload} {rows : List UfSavedRow}
    (reads : UfInsertionPayloadReads before.heap targets data)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (selection : ∀ row, row ∈ rows →
      readSubscript captured.heap (.reference saved.intervalRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.intervals) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.intervals row.key = some row.values)
    (complete : ∀ key, data.intervalRefs key ≠ none → key ∈ data.intervalOrder)
    (operations : SourceUfOperationsRun captured probe)
    (restore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals rows probe after) :
    after.heap targets.intervals = before.heap targets.intervals ∧
    (∀ key address, data.intervalRefs key = some (.reference address) → after.heap address = before.heap address) := by
  have frames := sourceUfInsertionRestore_rowEntryFrames reads capture operations
  have separate := sourceUfInsertionCapture_rowDictionariesSeparate reads capture
  exact sourceUfInsertionRestore_capturedIntervalRows reads capture selection frames.2.1
    (frames.2.2.2.2.2 rows selection) (frames.2.2.2.1.trans reads.intervals)
    separate.2 complete restore

end LNF.Reducible.DfsD3
