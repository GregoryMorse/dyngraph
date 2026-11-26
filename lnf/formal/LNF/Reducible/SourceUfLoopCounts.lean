module

public import LNF.Reducible.SourceUfForestOuterMemory
import LNF.Reducible.SourceDfsRestoreTargetAliases

public section

/-! Actual last helper statements: bind loop references, clear/update both
    dictionaries, slice counts and assign scheduler scalars from outer locals. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceUfLoopRestoreRun (self : Nat) (outer : List Value) (before : OwnedHeap) : OwnedHeap → Prop where
  | restore {parents parentSource types typeSource counts countSource : Nat} {work lastSize : Int}
      {parentBound typeBound countBound parentRestored typeRestored workBound after : OwnedHeap} {sliced : Heap}
      (parentLocal : outer[9]? = some (.reference parents))
      (parentSourceLocal : outer[10]? = some (.reference parentSource))
      (typeLocal : outer[11]? = some (.reference types))
      (typeSourceLocal : outer[12]? = some (.reference typeSource))
      (countLocal : outer[13]? = some (.reference counts))
      (countSourceLocal : outer[14]? = some (.reference countSource))
      (workLocal : outer[15]? = some (.integer work))
      (sizeLocal : outer[16]? = some (.integer lastSize))
      (parentWrite : ownedTreeAttributeAssign before self "loopParent" (.reference parents) = some parentBound)
      (typeWrite : ownedTreeAttributeAssign parentBound self "looptype" (.reference types) = some typeBound)
      (countWrite : ownedTreeAttributeAssign typeBound self "loopcounts" (.reference counts) = some countBound)
      (parentRestore : SourceShallowDictionaryRestoreRun parents parentSource countBound parentRestored)
      (typeRestore : SourceShallowDictionaryRestoreRun types typeSource parentRestored typeRestored)
      (countsRestore : arraySliceAssign typeRestored.heap (.reference counts) (.reference countSource) = some sliced)
      (workWrite : ownedTreeAttributeAssign ⟨sliced,typeRestored.owners⟩ self "work" (.integer work) = some workBound)
      (sizeWrite : ownedTreeAttributeAssign workBound self "last_size" (.integer lastSize) = some after) :
      SourceUfLoopRestoreRun self outer before after

theorem sourceUfLoopRestore_countsAndSchedule {before after : OwnedHeap} {self : Nat}
    {outer : List Value} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {values : List Value}
    (outerValues : outer = ufInsertionTupleValues targets saved)
    (typed : before.heap saved.countValues = some (.array values))
    (run : SourceUfLoopRestoreRun self outer before after) :
    after.heap targets.counts = some (.array values) ∧
    readAttribute after.heap (.reference self) "work" = some (.integer targets.work) ∧
    readAttribute after.heap (.reference self) "last_size" = some (.integer targets.lastSize) := by
  subst outer
  cases run with
  | @restore parents parentSource types typeSource counts countSource work lastSize parentBound typeBound countBound parentRestored typeRestored workBound after sliced parentLocal parentSourceLocal typeLocal typeSourceLocal countLocal countSourceLocal workLocal sizeLocal parentWrite typeWrite countWrite parentRestore typeRestore countsRestore workWrite sizeWrite =>
    have countsSame : counts = targets.counts := by simpa [ufInsertionTupleValues] using countLocal.symm
    have sourceSame : countSource = saved.countValues := by simpa [ufInsertionTupleValues] using countSourceLocal.symm
    have workSame : work = targets.work := by simpa [ufInsertionTupleValues] using workLocal.symm
    have sizeSame : lastSize = targets.lastSize := by simpa [ufInsertionTupleValues] using sizeLocal.symm
    subst counts countSource work lastSize
    have first := (ufAttributeAssign_arrayFrame typed parentWrite).trans typed
    have second := (ufAttributeAssign_arrayFrame first typeWrite).trans first
    have third := (ufAttributeAssign_arrayFrame second countWrite).trans second
    have fourth := (sourceShallowRestore_arrayFrame third parentRestore).trans third
    have fifth := (sourceShallowRestore_arrayFrame fourth typeRestore).trans fourth
    have slicedCounts := ufArraySlice_result fifth countsRestore
    have workCounts := (ufAttributeAssign_arrayFrame slicedCounts workWrite).trans slicedCounts
    have finalCounts := (ufAttributeAssign_arrayFrame workCounts sizeWrite).trans workCounts
    have workField : readAttribute workBound.heap (.reference self) "work" = some (.integer targets.work) := by
      rw [ufAttributeAssign_read workWrite "work"]
      simp only [ite_true]
    have finalWork := (ufAttributeAssign_namedFieldFrame (by decide : "work" ≠ "last_size") sizeWrite).trans workField
    have finalSize : readAttribute after.heap (.reference self) "last_size" = some (.integer targets.lastSize) := by
      rw [ufAttributeAssign_read sizeWrite "last_size"]
      simp only [ite_true]
    exact ⟨finalCounts,finalWork,finalSize⟩

theorem sourceUfInsertionRestore_loopCountsAndSchedule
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
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState)
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState)
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after)
    (forestRun : SourceUfForestRestoreRun self outer after forestAfter)
    (loopRun : SourceUfLoopRestoreRun self outer forestAfter final) :
    final.heap targets.counts = before.heap targets.counts ∧
    readAttribute final.heap (.reference self) "work" = some (.integer targets.work) ∧
    readAttribute final.heap (.reference self) "last_size" = some (.integer targets.lastSize) := by
  have inputs := sourceUfInsertionRestore_forestOuterMemory forestOwnedBefore lpTyped storage reads capture operations
    outerUnpack prefixRun childSelection intervalSelection childRestore interleave intervalRestore reverseRestore forestRun
  have tupleCaptured := sourceUfInsertionCapture_tuple capture
  have tupleProbe := (sourceUfOperations_arrayFrame tupleCaptured operations).trans tupleCaptured
  have outerValues : outer = ufInsertionTupleValues targets saved := by
    cases outerUnpack with
    | unpack read length => exact Object.array.inj (Option.some.inj (read.symm.trans tupleProbe))
  have results := sourceUfLoopRestore_countsAndSchedule outerValues inputs.2.2.1 loopRun
  exact ⟨results.1.trans reads.counts.symm,results.2⟩

end LNF.Reducible.DfsD3
