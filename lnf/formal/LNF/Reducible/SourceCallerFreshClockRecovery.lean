module

public import LNF.Reducible.SourceCallerNodeClockEffects

public section

/-! Entire SAME single registration/reject/cleanup BODY original clock inverse.
    Actual capture/restore/current rows/enabled mutable crosscheck are bound
    without idempotence or supplied middle/after clock/ownership certificates.
    Outer guards, two-node ranges and every legal caller domain remain. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerSingleFreshReject_clockData {before added inserted withdrawn after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {saved : DfsSnapshotPayload} {source target : Int}
    {node root low ending : Int} {data : Int → Option (List Value)} {order : List Int}
    {reverseData : Int → Option Value} {reverseOrder : List Int}
    (memory : SourceJointCallerMemory before layout)
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root))
    (view : SnapshotDictionaryLists before.heap layout.intervals data order) (absent : data node = none) (orderAbsent : node ∉ order)
    (rootData : data root = some [.integer low,.integer ending]) (rootPre : low ≠ ending + 2)
    (reverseTyped : before.heap layout.reverse = some (.dictionary reverseData reverseOrder))
    (reverseEnd : reverseData ending = some (.integer root))
    (reverseNext : reverseData (ending + 1) = none) (reverseLast : reverseData (ending + 2) = none)
    (nextOrderAbsent : ending + 1 ∉ reverseOrder) (lastOrderAbsent : ending + 2 ∉ reverseOrder)
    (add : SourceCallerInsertionRegisterRun layout node before added)
    (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target added inserted)
    (rollback : SourceRedSeqInsertionRollbackRun layout capture source target saved inserted withdrawn)
    (remove : SourceCallerInsertionCleanupRun layout node withdrawn after) :
    SourceJointCallerMemory after layout ∧ SnapshotDictionaryLists after.heap layout.intervals data order ∧ after.heap layout.reverse = before.heap layout.reverse ∧ after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  have addedData := sourceCallerInsertionRegisterRun_clockData memory rootRead view absent rootData reverseTyped reverseEnd reverseNext reverseLast add
  have addedMemory := sourceCallerInsertionRegisterRun_memory memory add
  have reads := sourceCallerEdgeRun_beforeDfsReads (sourceRedSeqInsertionRollbackRun_beforeReads rollback) insert
  have restored := sourceRedSeqInsertionRollbackRun_beforeEdgeData addedMemory reads insert rollback
  have intervalSame := nodeTree_dictionaryLists_unique reads.intervalData addedData.1
  have restoredIntervals : SnapshotDictionaryLists withdrawn.heap layout.intervals
      (snapshotListDataSet (snapshotListDataSet data node [.integer ending,.integer (ending + 1)]) root [.integer low,.integer (ending + 2)]) (order ++ [node]) := by
    simpa only [intervalSame.1,intervalSame.2] using restored.2.1.intervalData
  have reverseSame := Object.dictionary.inj (Option.some.inj (reads.reverseData.symm.trans addedData.2.1))
  have restoredReverse : withdrawn.heap layout.reverse = some (.dictionary
      (fun key => if key = ending + 2 then some (.integer root) else if key = ending + 1 then some (.integer node) else if key = ending then some (.integer node) else reverseData key)
      ((reverseOrder ++ [ending + 1]) ++ [ending + 2])) := by
    simpa only [reverseSame.1,reverseSame.2] using restored.2.1.reverseData
  have treeSame : withdrawn.heap layout.dfs.tree = before.heap layout.dfs.tree := restored.2.2.1.trans addedData.2.2
  have currentRoot : readAttribute withdrawn.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root) := by
    simpa only [readAttribute,treeSame] using rootRead
  have removed := sourceCallerInsertionCleanupRun_lastClockData restored.1 currentRoot restoredIntervals absent orderAbsent rootData rootPre
    restoredReverse reverseEnd reverseNext reverseLast nextOrderAbsent lastOrderAbsent remove
  exact ⟨sourceCallerInsertionCleanupRun_memory restored.1 remove,removed.1,removed.2.1.trans reverseTyped.symm,removed.2.2.trans treeSame⟩

theorem sourceJointCallerConstructor_singleFreshReject_clockData {origin initialized before added inserted withdrawn after : OwnedHeap} {initialRoot : Int} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {saved : DfsSnapshotPayload} {source target : Int}
    {node root low ending : Int} {data : Int → Option (List Value)} {order : List Int}
    {reverseData : Int → Option Value} {reverseOrder : List Int}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout initialRoot origin initialized)
    (updates : SourceJointCallerWholeInsertionHistory layout initialized before)
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root))
    (view : SnapshotDictionaryLists before.heap layout.intervals data order) (absent : data node = none) (orderAbsent : node ∉ order)
    (rootData : data root = some [.integer low,.integer ending]) (rootPre : low ≠ ending + 2)
    (reverseTyped : before.heap layout.reverse = some (.dictionary reverseData reverseOrder))
    (reverseEnd : reverseData ending = some (.integer root))
    (reverseNext : reverseData (ending + 1) = none) (reverseLast : reverseData (ending + 2) = none)
    (nextOrderAbsent : ending + 1 ∉ reverseOrder) (lastOrderAbsent : ending + 2 ∉ reverseOrder)
    (add : SourceCallerInsertionRegisterRun layout node before added)
    (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target added inserted)
    (rollback : SourceRedSeqInsertionRollbackRun layout capture source target saved inserted withdrawn)
    (remove : SourceCallerInsertionCleanupRun layout node withdrawn after) :
    SourceJointCallerMemory after layout ∧ SnapshotDictionaryLists after.heap layout.intervals data order ∧ after.heap layout.reverse = before.heap layout.reverse ∧ after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  exact sourceCallerSingleFreshReject_clockData (sourceJointCallerConstructorWholeInsertion_current live init updates)
    rootRead view absent orderAbsent rootData rootPre reverseTyped reverseEnd reverseNext reverseLast
    nextOrderAbsent lastOrderAbsent add insert rollback remove

end LNF.Reducible.DfsD3
