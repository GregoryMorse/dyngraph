module

public import LNF.Reducible.SourceUfLoopFrames

public section

/-! Actual full-helper preservation of DFS containers and all captured old rows.
Container aliases with loop targets are handled by proved original rollback. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfInsertionRestore_loopDfsContainers
    {before captured probe prefixState childState interState rowState after forestAfter final : OwnedHeap}
    {self graph : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {data : UfInsertionPayload} {childRows intervalRows : List UfSavedRow}
    {outer : List Value} {lpAttrs : String → Option Value} {lpOrder : List String}
    (forestOwnedBefore : before.owners targets.forest = some (.privateStorage 72))
    (lpTyped : before.heap targets.lp = some (.attributes lpAttrs lpOrder))
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse graph)
    (reads : UfInsertionPayloadReads before.heap targets data)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (operations : SourceUfOperationsRun captured probe)
    (outerUnpack : SourceUfTupleUnpackRun 17 saved.tuple probe outer)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple probe prefixState)
    (childSelection : ∀ row, row ∈ childRows →
      readSubscript captured.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.children row.key = some row.values)
    (intervalSelection : ∀ row, row ∈ intervalRows →
      readSubscript captured.heap (.reference saved.intervalRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.intervals) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.intervals row.key = some row.values)
    (childComplete : ∀ key, data.childRefs key ≠ none → key ∈ data.childOrder)
    (intervalComplete : ∀ key, data.intervalRefs key ≠ none → key ∈ data.intervalOrder)
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState)
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState)
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after)
    (forestRun : SourceUfForestRestoreRun self outer after forestAfter)
    (loopRun : SourceUfLoopRestoreRun self outer forestAfter final) :
    final.heap targets.reverse = before.heap targets.reverse ∧
    final.heap targets.children = before.heap targets.children ∧
    (∀ key address, data.childRefs key = some (.reference address) → final.heap address = before.heap address) ∧
    final.heap targets.intervals = before.heap targets.intervals ∧
    (∀ key address, data.intervalRefs key = some (.reference address) → final.heap address = before.heap address) := by
  have dfs := sourceUfInsertionRestore_forestLinks_dfsFrames forestOwnedBefore lpTyped storage reads capture operations
    outerUnpack prefixRun childSelection intervalSelection childComplete intervalComplete childRestore interleave
    intervalRestore reverseRestore forestRun
  have dictionaries := sourceUfInsertionRestore_loopDictionaries forestOwnedBefore lpTyped storage reads capture operations
    outerUnpack prefixRun childSelection intervalSelection childRestore interleave intervalRestore reverseRestore forestRun loopRun
  have counts := sourceUfInsertionRestore_loopCountsAndSchedule forestOwnedBefore lpTyped storage reads capture operations
    outerUnpack prefixRun childSelection intervalSelection childRestore interleave intervalRestore reverseRestore forestRun loopRun
  have tupleCaptured := sourceUfInsertionCapture_tuple capture
  have tupleProbe := (sourceUfOperations_arrayFrame tupleCaptured operations).trans tupleCaptured
  have outerValues : outer = ufInsertionTupleValues targets saved := by
    cases outerUnpack with
    | unpack read length => exact Object.array.inj (Option.some.inj (read.symm.trans tupleProbe))
  have dictionaryFrame : ∀ address entries order,
      before.heap address = some (.dictionary entries order) →
      forestAfter.heap address = before.heap address → final.heap address = before.heap address := by
    intro address entries order typed restored
    by_cases parentAlias : address = targets.parents
    · simpa only [parentAlias] using dictionaries.1
    by_cases typeAlias : address = targets.types
    · simpa only [typeAlias] using dictionaries.2
    exact (sourceUfLoopRestore_dictionaryFrame outerValues (restored.trans typed) parentAlias typeAlias loopRun).trans restored
  have arrayFrame : ∀ address values, before.heap address = some (.array values) →
      forestAfter.heap address = before.heap address → final.heap address = before.heap address := by
    intro address values typed restored
    by_cases countAlias : address = targets.counts
    · simpa only [countAlias] using counts.1
    exact (sourceUfLoopRestore_arrayFrame outerValues (restored.trans typed) countAlias loopRun).trans restored
  refine ⟨dictionaryFrame _ _ _ reads.dfs.reverseData dfs.2.1,
    dictionaryFrame _ _ _ reads.children dfs.2.2.1,?_,
    dictionaryFrame _ _ _ reads.intervals dfs.2.2.2.2.1,?_⟩
  · intro key address ref
    have stored : snapshotStoredEntries before.heap targets.children key = some (.reference address) := by
      simpa only [snapshotStoredEntries,reads.children] using ref
    obtain ⟨cell,values,reference,typed,payload⟩ := reads.dfs.childrenData.cells key _ stored
    have same : cell = address := (Value.reference.inj reference).symm
    subst cell
    exact arrayFrame address values typed (dfs.2.2.2.1 key address ref)
  · intro key address ref
    have stored : snapshotStoredEntries before.heap targets.intervals key = some (.reference address) := by
      simpa only [snapshotStoredEntries,reads.intervals] using ref
    obtain ⟨cell,values,reference,typed,payload⟩ := reads.dfs.intervalData.cells key _ stored
    have same : cell = address := (Value.reference.inj reference).symm
    subst cell
    exact arrayFrame address values typed (dfs.2.2.2.2.2 key address ref)

end LNF.Reducible.DfsD3
