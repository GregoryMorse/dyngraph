module

public import LNF.Reducible.SourceCallerTwoNodeClockEffects
import LNF.Reducible.SourceCallerFreshClockRecovery

public section

/-! Whole SAME two-fresh-node registration/reject/cleanup body clock recovery.
    Capture binds produced registration clocks; restore supplies current rows;
    a then b cleanup derives its three-event and one-event ranges. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerTwoFreshReject_clockData {before first added inserted withdrawn cleaned after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {saved : DfsSnapshotPayload} {source target : Int}
    {one two root low ending : Int} {data : Int → Option (List Value)} {order : List Int}
    {reverseData : Int → Option Value} {reverseOrder : List Int}
    (memory : SourceJointCallerMemory before layout)
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root))
    (view : SnapshotDictionaryLists before.heap layout.intervals data order)
    (differentNodes : one ≠ two) (firstAbsent : data one = none) (secondAbsent : data two = none)
    (firstOrderAbsent : one ∉ order) (secondOrderAbsent : two ∉ order)
    (rootData : data root = some [.integer low,.integer ending])
    (rootPreTwo : low ≠ ending + 2) (rootPreFour : low ≠ ending + 4)
    (reverseTyped : before.heap layout.reverse = some (.dictionary reverseData reverseOrder))
    (reverseEnd : reverseData ending = some (.integer root))
    (reverseNext : reverseData (ending + 1) = none) (reverseLast : reverseData (ending + 2) = none)
    (reverseThird : reverseData (ending + 3) = none) (reverseFourth : reverseData (ending + 4) = none)
    (nextOrderAbsent : ending + 1 ∉ reverseOrder) (lastOrderAbsent : ending + 2 ∉ reverseOrder)
    (thirdOrderAbsent : ending + 3 ∉ reverseOrder) (fourthOrderAbsent : ending + 4 ∉ reverseOrder)
    (firstAdd : SourceCallerInsertionRegisterRun layout one before first)
    (secondAdd : SourceCallerInsertionRegisterRun layout two first added)
    (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target added inserted)
    (rollback : SourceRedSeqInsertionRollbackRun layout capture source target saved inserted withdrawn)
    (firstRemove : SourceCallerInsertionCleanupRun layout one withdrawn cleaned)
    (secondRemove : SourceCallerInsertionCleanupRun layout two cleaned after) :
    SourceJointCallerMemory after layout ∧ SnapshotDictionaryLists after.heap layout.intervals data order ∧
    after.heap layout.reverse = before.heap layout.reverse ∧ after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  have addedData := sourceCallerInsertionRegisterTwoRuns_clockData memory rootRead view differentNodes firstAbsent secondAbsent rootData
    reverseTyped reverseEnd reverseNext reverseLast reverseThird reverseFourth firstAdd secondAdd
  have firstMemory := sourceCallerInsertionRegisterRun_memory memory firstAdd
  have addedMemory := sourceCallerInsertionRegisterRun_memory firstMemory secondAdd
  have reads := sourceCallerEdgeRun_beforeDfsReads (sourceRedSeqInsertionRollbackRun_beforeReads rollback) insert
  have restored := sourceRedSeqInsertionRollbackRun_beforeEdgeData addedMemory reads insert rollback
  have intervalSame := nodeTree_dictionaryLists_unique reads.intervalData addedData.1
  have restoredIntervals : SnapshotDictionaryLists withdrawn.heap layout.intervals
      (freshNodeClockData (freshNodeClockData data one root low ending) two root low (ending + 2)) ((order ++ [one]) ++ [two]) := by
    simpa only [intervalSame.1,intervalSame.2] using restored.2.1.intervalData
  have reverseSame := Object.dictionary.inj (Option.some.inj (reads.reverseData.symm.trans addedData.2.1))
  have restoredReverse : withdrawn.heap layout.reverse = some (.dictionary
      (freshNodeReverseData (freshNodeReverseData reverseData one root ending) two root (ending + 2))
      ((((reverseOrder ++ [ending + 1]) ++ [ending + 2]) ++ [(ending + 2) + 1]) ++ [(ending + 2) + 2])) := by
    simpa only [reverseSame.1,reverseSame.2] using restored.2.1.reverseData
  have treeSame : withdrawn.heap layout.dfs.tree = before.heap layout.dfs.tree := restored.2.2.1.trans addedData.2.2
  have currentRoot : readAttribute withdrawn.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root) := by
    simpa only [readAttribute,treeSame] using rootRead
  have firstRemoved := sourceCallerInsertionCleanupRun_firstOfTwoClockData restored.1 currentRoot restoredIntervals differentNodes
    firstAbsent secondAbsent firstOrderAbsent rootData rootPreFour restoredReverse reverseThird reverseFourth thirdOrderAbsent fourthOrderAbsent firstRemove
  have cleanedMemory := sourceCallerInsertionCleanupRun_memory restored.1 firstRemove
  have cleanedTree : cleaned.heap layout.dfs.tree = before.heap layout.dfs.tree := firstRemoved.2.2.trans treeSame
  have cleanedRoot : readAttribute cleaned.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root) := by
    simpa only [readAttribute,cleanedTree] using rootRead
  have secondRemoved := sourceCallerInsertionCleanupRun_lastClockData cleanedMemory cleanedRoot firstRemoved.1 secondAbsent secondOrderAbsent
    rootData rootPreTwo firstRemoved.2.1 reverseEnd reverseNext reverseLast nextOrderAbsent lastOrderAbsent secondRemove
  exact ⟨sourceCallerInsertionCleanupRun_memory cleanedMemory secondRemove,secondRemoved.1,
    secondRemoved.2.1.trans reverseTyped.symm,secondRemoved.2.2.trans cleanedTree⟩

theorem sourceJointCallerConstructor_twoFreshReject_clockData {origin initialized : OwnedHeap} {initialRoot : Int} {before first added inserted withdrawn cleaned after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {saved : DfsSnapshotPayload} {source target : Int}
    {one two root low ending : Int} {data : Int → Option (List Value)} {order : List Int}
    {reverseData : Int → Option Value} {reverseOrder : List Int}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout initialRoot origin initialized)
    (updates : SourceJointCallerWholeInsertionHistory layout initialized before)
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root))
    (view : SnapshotDictionaryLists before.heap layout.intervals data order)
    (differentNodes : one ≠ two) (firstAbsent : data one = none) (secondAbsent : data two = none)
    (firstOrderAbsent : one ∉ order) (secondOrderAbsent : two ∉ order)
    (rootData : data root = some [.integer low,.integer ending])
    (rootPreTwo : low ≠ ending + 2) (rootPreFour : low ≠ ending + 4)
    (reverseTyped : before.heap layout.reverse = some (.dictionary reverseData reverseOrder))
    (reverseEnd : reverseData ending = some (.integer root))
    (reverseNext : reverseData (ending + 1) = none) (reverseLast : reverseData (ending + 2) = none)
    (reverseThird : reverseData (ending + 3) = none) (reverseFourth : reverseData (ending + 4) = none)
    (nextOrderAbsent : ending + 1 ∉ reverseOrder) (lastOrderAbsent : ending + 2 ∉ reverseOrder)
    (thirdOrderAbsent : ending + 3 ∉ reverseOrder) (fourthOrderAbsent : ending + 4 ∉ reverseOrder)
    (firstAdd : SourceCallerInsertionRegisterRun layout one before first)
    (secondAdd : SourceCallerInsertionRegisterRun layout two first added)
    (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target added inserted)
    (rollback : SourceRedSeqInsertionRollbackRun layout capture source target saved inserted withdrawn)
    (firstRemove : SourceCallerInsertionCleanupRun layout one withdrawn cleaned)
    (secondRemove : SourceCallerInsertionCleanupRun layout two cleaned after) :
    SourceJointCallerMemory after layout ∧ SnapshotDictionaryLists after.heap layout.intervals data order ∧
    after.heap layout.reverse = before.heap layout.reverse ∧ after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  exact sourceCallerTwoFreshReject_clockData (sourceJointCallerConstructorWholeInsertion_current live init updates)
    rootRead view differentNodes firstAbsent secondAbsent firstOrderAbsent secondOrderAbsent rootData rootPreTwo rootPreFour
    reverseTyped reverseEnd reverseNext reverseLast reverseThird reverseFourth nextOrderAbsent lastOrderAbsent thirdOrderAbsent fourthOrderAbsent
    firstAdd secondAdd insert rollback firstRemove secondRemove

end LNF.Reducible.DfsD3
