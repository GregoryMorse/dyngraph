module

public import LNF.Reducible.SourceCallerClockPayloadFrames

public section

/-! Whole actual registration/cleanup clock payload effects. Graph source
    prefixes, d operands, complete DFS methods and BOTH LNF tuple operands
    remain in their source order; all current metadata/frames are derived. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerInsertionRegisterRun_clockData {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {node root low ending : Int} {data : Int → Option (List Value)} {order : List Int}
    {reverseData : Int → Option Value} {reverseOrder : List Int}
    (memory : SourceJointCallerMemory before layout)
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root))
    (view : SnapshotDictionaryLists before.heap layout.intervals data order) (absent : data node = none)
    (rootData : data root = some [.integer low,.integer ending])
    (reverseTyped : before.heap layout.reverse = some (.dictionary reverseData reverseOrder))
    (reverseEnd : reverseData ending = some (.integer root))
    (reverseNext : reverseData (ending + 1) = none) (reverseLast : reverseData (ending + 2) = none)
    (run : SourceCallerInsertionRegisterRun layout node before after) :
    SnapshotDictionaryLists after.heap layout.intervals
      (snapshotListDataSet (snapshotListDataSet data node [.integer ending,.integer (ending + 1)]) root [.integer low,.integer (ending + 2)]) (order ++ [node]) ∧
    after.heap layout.reverse = some (.dictionary
      (fun key => if key = ending + 2 then some (.integer root) else if key = ending + 1 then some (.integer node) else if key = ending then some (.integer node) else reverseData key)
      ((reverseOrder ++ [ending + 1]) ++ [ending + 2])) ∧ after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  have storage := callerGraphStorage_successors memory.storage
  obtain ⟨originalClock⟩ := storage.core.clock
  cases run with
  | @register succState predState dfsState afterState succCell predCell childCell intervalCell succ pred operands dfs lnf =>
    have first := sourceJointCallerMemory_graphMutation memory (Or.inl rfl) (.freshEmpty succ)
    have clock1 := sourceGraphCellStore_clockPayloadFrame memory.storage.core.live memory.storage.successors.owned succ
    have tree1 := sourceGraphCellStore_ownedTreeFrame memory.storage.core.live memory.storage.successors.owned succ
    have second := sourceJointCallerMemory_graphMutation first (Or.inr rfl) (.freshEmpty pred)
    have clock2 := sourceGraphCellStore_clockPayloadFrame first.storage.core.live first.storage.predecessors.owned pred
    have tree2 := sourceGraphCellStore_ownedTreeFrame first.storage.core.live first.storage.predecessors.owned pred
    have prefixClock := storedRegionFrame_trans clock1 clock2
    have prefixTree := nodeClock_ownedTreeFrame_trans tree1 tree2
    have currentView := callerClockPayload_intervals originalClock view prefixClock
    have currentReverse := (callerClockPayload_reverse originalClock prefixClock).trans reverseTyped
    have currentRoot := (ownedTreeFrame_attribute prefixTree storage.core.fields.owned "virtual_root").trans rootRead
    have data := sourceAddNodeDfs_clockData (callerGraphStorage_successors second.storage) currentRoot currentView absent rootData
      currentReverse reverseEnd reverseNext reverseLast dfs
    have dfsMemory := sourceJointCallerMemory_dfsAddNode second dfs
    obtain ⟨dfsClock⟩ := dfsMemory.storage.core.clock
    have effects := (sourceLnfMaintainedWriteHistory_result dfsMemory.storage dfsMemory.lnf
      (sourceLnfAddNodeRun_history dfsMemory.lnf lnf)).2.2
    have tailClock := sourceLnfOutsideFrame_clockPayload effects
    have tailTree := sourceLnfOutsideFrame_ownedTree effects
    obtain ⟨attributes,attributeOrder,typed⟩ := second.storage.core.fields.attributes
    have dfsTree := sourceAddNodeDfs_attributeFrame (callerGraphStorage_successors second.storage) typed dfs
    exact ⟨callerClockPayload_intervals dfsClock data.1 tailClock,
      (callerClockPayload_reverse dfsClock tailClock).trans data.2,
      (tailTree _ .treeAttributes dfsMemory.storage.core.fields.owned rfl).1.trans
        (dfsTree.trans (prefixTree _ .treeAttributes storage.core.fields.owned rfl).1)⟩

theorem sourceCallerInsertionCleanupRun_lastClockData {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {node root low ending : Int} {data : Int → Option (List Value)} {order : List Int}
    {reverseData : Int → Option Value} {reverseOrder : List Int}
    (memory : SourceJointCallerMemory before layout)
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root))
    (view : SnapshotDictionaryLists before.heap layout.intervals
      (snapshotListDataSet (snapshotListDataSet data node [.integer ending,.integer (ending + 1)]) root [.integer low,.integer (ending + 2)]) (order ++ [node]))
    (absent : data node = none) (orderAbsent : node ∉ order) (rootData : data root = some [.integer low,.integer ending])
    (rootPre : low ≠ ending + 2)
    (reverseTyped : before.heap layout.reverse = some (.dictionary
      (fun key => if key = ending + 2 then some (.integer root) else if key = ending + 1 then some (.integer node) else if key = ending then some (.integer node) else reverseData key)
      ((reverseOrder ++ [ending + 1]) ++ [ending + 2])))
    (reverseEnd : reverseData ending = some (.integer root))
    (reverseNext : reverseData (ending + 1) = none) (reverseLast : reverseData (ending + 2) = none)
    (nextOrderAbsent : ending + 1 ∉ reverseOrder) (lastOrderAbsent : ending + 2 ∉ reverseOrder)
    (run : SourceCallerInsertionCleanupRun layout node before after) :
    SnapshotDictionaryLists after.heap layout.intervals data order ∧ after.heap layout.reverse = some (.dictionary reverseData reverseOrder) ∧ after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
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
    have data := sourceRemoveNodeDfs_lastClockData (callerGraphStorage_successors second.storage) currentRoot currentView
      absent orderAbsent rootData rootPre currentReverse reverseEnd reverseNext reverseLast nextOrderAbsent lastOrderAbsent dfs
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
