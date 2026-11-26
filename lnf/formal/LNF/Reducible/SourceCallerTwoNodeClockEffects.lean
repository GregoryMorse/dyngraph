module

public import LNF.Reducible.SourceNodeClockFirstOfTwo
import LNF.Reducible.SourceCallerNodeClockEffects

public section

/-! SAME two registration bodies and first cleanup body. Graph prefixes,
    DFS methods, both LNF tuple operands and current metadata remain literal. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerInsertionRegisterTwoRuns_clockData {before first after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {one two root low ending : Int} {data : Int → Option (List Value)} {order : List Int}
    {reverseData : Int → Option Value} {reverseOrder : List Int}
    (memory : SourceJointCallerMemory before layout)
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root))
    (view : SnapshotDictionaryLists before.heap layout.intervals data order)
    (differentNodes : one ≠ two) (firstAbsent : data one = none) (secondAbsent : data two = none)
    (rootData : data root = some [.integer low,.integer ending])
    (reverseTyped : before.heap layout.reverse = some (.dictionary reverseData reverseOrder))
    (reverseEnd : reverseData ending = some (.integer root))
    (reverseNext : reverseData (ending + 1) = none) (reverseLast : reverseData (ending + 2) = none)
    (reverseThird : reverseData (ending + 3) = none) (reverseFourth : reverseData (ending + 4) = none)
    (firstRun : SourceCallerInsertionRegisterRun layout one before first)
    (secondRun : SourceCallerInsertionRegisterRun layout two first after) :
    SnapshotDictionaryLists after.heap layout.intervals
      (freshNodeClockData (freshNodeClockData data one root low ending) two root low (ending + 2)) ((order ++ [one]) ++ [two]) ∧
    after.heap layout.reverse = some (.dictionary
      (freshNodeReverseData (freshNodeReverseData reverseData one root ending) two root (ending + 2))
      ((((reverseOrder ++ [ending + 1]) ++ [ending + 2]) ++ [(ending + 2) + 1]) ++ [(ending + 2) + 2])) ∧
    after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  have firstData := sourceCallerInsertionRegisterRun_clockData memory rootRead view firstAbsent rootData reverseTyped reverseEnd reverseNext reverseLast firstRun
  have firstMemory := sourceCallerInsertionRegisterRun_memory memory firstRun
  have firstRoot : readAttribute first.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root) := by
    simpa only [readAttribute,firstData.2.2] using rootRead
  have secondNotRoot : two ≠ root := by intro same; rw [same,rootData] at secondAbsent; cases secondAbsent
  have currentAbsent : freshNodeClockData data one root low ending two = none := by
    simp [freshNodeClockData,snapshotListDataSet,secondNotRoot,Ne.symm differentNodes,secondAbsent]
  have currentRoot : freshNodeClockData data one root low ending root = some [.integer low,.integer (ending + 2)] := by
    simp [freshNodeClockData,snapshotListDataSet]
  have currentEnd : freshNodeReverseData reverseData one root ending (ending + 2) = some (.integer root) := by simp [freshNodeReverseData]
  have currentNext : freshNodeReverseData reverseData one root ending ((ending + 2) + 1) = none := by
    have n1 : (ending + 2) + 1 ≠ ending + 2 := by omega
    have n2 : (ending + 2) + 1 ≠ ending + 1 := by omega
    have n3 : (ending + 2) + 1 ≠ ending := by omega
    simp only [freshNodeReverseData,ite_eq_right n1,ite_eq_right n2,ite_eq_right n3]
    simpa only [Int.add_assoc,Int.reduceAdd] using reverseThird
  have currentLast : freshNodeReverseData reverseData one root ending ((ending + 2) + 2) = none := by
    have n1 : (ending + 2) + 2 ≠ ending + 2 := by omega
    have n2 : (ending + 2) + 2 ≠ ending + 1 := by omega
    have n3 : (ending + 2) + 2 ≠ ending := by omega
    simp only [freshNodeReverseData,ite_eq_right n1,ite_eq_right n2,ite_eq_right n3]
    simpa only [Int.add_assoc,Int.reduceAdd] using reverseFourth
  have secondData := sourceCallerInsertionRegisterRun_clockData firstMemory firstRoot firstData.1 currentAbsent currentRoot
    firstData.2.1 currentEnd currentNext currentLast secondRun
  exact ⟨secondData.1,secondData.2.1,secondData.2.2.trans firstData.2.2⟩

theorem sourceCallerInsertionCleanupRun_firstOfTwoClockData {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {one two root low ending : Int} {data : Int → Option (List Value)} {order : List Int}
    {reverseData : Int → Option Value} {reverseOrder : List Int}
    (memory : SourceJointCallerMemory before layout)
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root))
    (view : SnapshotDictionaryLists before.heap layout.intervals
      (freshNodeClockData (freshNodeClockData data one root low ending) two root low (ending + 2)) ((order ++ [one]) ++ [two]))
    (differentNodes : one ≠ two) (firstAbsent : data one = none) (secondAbsent : data two = none)
    (firstOrderAbsent : one ∉ order) (rootData : data root = some [.integer low,.integer ending])
    (rootPre : low ≠ ending + 4)
    (reverseTyped : before.heap layout.reverse = some (.dictionary
      (freshNodeReverseData (freshNodeReverseData reverseData one root ending) two root (ending + 2))
      ((((reverseOrder ++ [ending + 1]) ++ [ending + 2]) ++ [(ending + 2) + 1]) ++ [(ending + 2) + 2])))
    (thirdAbsentEntry : reverseData (ending + 3) = none) (fourthAbsentEntry : reverseData (ending + 4) = none)
    (thirdOrderAbsent : ending + 3 ∉ reverseOrder) (fourthOrderAbsent : ending + 4 ∉ reverseOrder)
    (run : SourceCallerInsertionCleanupRun layout one before after) :
    SnapshotDictionaryLists after.heap layout.intervals (freshNodeClockData data two root low ending) (order ++ [two]) ∧
    after.heap layout.reverse = some (.dictionary (freshNodeReverseData reverseData two root ending) ((reverseOrder ++ [ending + 1]) ++ [ending + 2])) ∧
    after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  have storage := callerGraphStorage_successors memory.storage
  obtain ⟨originalClock⟩ := storage.core.clock
  cases run with
  | @cleanup succHeap predHeap dfsState afterState succ pred operands dfs lnf =>
    have first := sourceJointCallerMemory_graphMutation memory (Or.inl rfl) (.deleteKey succ)
    have clock1 := callerClockPayload_dictionaryDelete memory.storage.successors.owned succ
    have tree1 := nodeClock_delete_treeFrame memory.storage.successors.owned rfl succ
    have second := sourceJointCallerMemory_graphMutation (before := ⟨_,before.owners⟩) first (Or.inr rfl) (.deleteKey pred)
    have clock2 := callerClockPayload_dictionaryDelete (before := ⟨_,before.owners⟩) first.storage.predecessors.owned pred
    have tree2 := nodeClock_delete_treeFrame (before := ⟨_,before.owners⟩) first.storage.predecessors.owned rfl pred
    have prefixClock := storedRegionFrame_trans clock1 clock2
    have prefixTree := nodeClock_ownedTreeFrame_trans tree1 tree2
    have currentView := callerClockPayload_intervals originalClock view prefixClock
    have currentReverse := (callerClockPayload_reverse originalClock prefixClock).trans reverseTyped
    have currentRoot := (ownedTreeFrame_attribute prefixTree storage.core.fields.owned "virtual_root").trans rootRead
    have data := sourceRemoveNodeDfs_firstOfTwoClockData (callerGraphStorage_successors second.storage) currentRoot currentView
      differentNodes firstAbsent secondAbsent firstOrderAbsent rootData rootPre currentReverse thirdAbsentEntry fourthAbsentEntry thirdOrderAbsent fourthOrderAbsent dfs
    have dfsMemory := sourceJointCallerMemory_dfsRemoveNode (before := ⟨_,before.owners⟩) second dfs
    obtain ⟨dfsClock⟩ := dfsMemory.storage.core.clock
    have effects := (sourceLnfMaintainedWriteHistory_result dfsMemory.storage dfsMemory.lnf
      (sourceLnfRemoveNodeCallRun_history dfsMemory.lnf lnf)).2.2
    have tailClock := sourceLnfOutsideFrame_clockPayload effects
    have tailTree := sourceLnfOutsideFrame_ownedTree effects
    obtain ⟨attributes,attributeOrder,typed⟩ := second.storage.core.fields.attributes
    have dfsTree := maintainedHistory_attributeFrame typed (sourceRemoveNodeDfs_history (callerGraphStorage_successors second.storage) dfs)
    exact ⟨callerClockPayload_intervals dfsClock data.1 tailClock,
      (callerClockPayload_reverse dfsClock tailClock).trans data.2,
      (tailTree _ .treeAttributes dfsMemory.storage.core.fields.owned rfl).1.trans
        (dfsTree.trans (prefixTree _ .treeAttributes storage.core.fields.owned rfl).1)⟩

end LNF.Reducible.DfsD3
