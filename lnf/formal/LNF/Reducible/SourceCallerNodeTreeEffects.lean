module

public import LNF.Reducible.SourceFreshDfsTreeRestoreRecovery

public section

/-! Actual graph registration/cleanup and LNF writes protect Tree payloads.
    Complete caller node bodies derive Tree contents in source order; no
    after frame/contents or current receiver interface is supplied. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceLnfOutsideFrame_ownedTree {before after : OwnedHeap}
    (frame : SourceLnfOutsideFrame before after) : OwnedTreeFrame before after := by
  intro address role owned tree
  cases role <;> simp [StorageRole.isTree] at tree
  all_goals exact frame _ _ owned (by simp [SourceLnfOutsideRegion])

theorem sourceGraphCellStore_ownedTreeFrame {before after : OwnedHeap} {dictionary cell : Nat} {node : Int} {values : List Value}
    (live : StorageLive before) (owned : before.owners dictionary = some graphDictionaryRole)
    (run : SourceGraphCellStoreRun dictionary node cell values before after) : OwnedTreeFrame before after := by
  cases run with
  | store allocate assign =>
    have first := ownedTreeFrame_allocation live allocate
    have current := (allocateOwned_old_frame live owned allocate).2.trans owned
    exact nodeClock_ownedTreeFrame_trans first
      (ownedTreeFrame_ofHeapFrame (dictionaryWrite_foreign_frame current rfl assign))

theorem sourceCallerInsertionRegisterRun_treeData {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {parents roots : Nat}
    {node root : Int} {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues rootsValues : List Value}
    (memory : SourceJointCallerMemory before layout)
    (treeTyped : ∃ entries order, before.heap layout.dfs.tree = some (.attributes entries order))
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root))
    (parentRead : readAttribute before.heap (.reference layout.dfs.tree) "pred" = some (.reference parents))
    (rootsRead : readAttribute before.heap (.reference layout.dfs.tree) "root_succ" = some (.reference roots))
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (rootsTyped : before.heap roots = some (.array rootsValues))
    (childrenView : SnapshotDictionaryLists before.heap layout.dfs.successors childData childOrder)
    (childAbsent : childData node = none) (parentAbsent : parentData node = none)
    (rootData : childData root = some rootValues)
    (run : SourceCallerInsertionRegisterRun layout node before after) :
    SnapshotDictionaryLists after.heap layout.dfs.successors
      (snapshotListDataSet (snapshotListDataSet childData node []) root (rootValues ++ [.integer node])) (childOrder ++ [node]) ∧
      after.heap parents = some (.dictionary (fun current => if current = node then some (.integer root) else parentData current) (parentOrder ++ [node])) ∧
      after.heap roots = some (.array (rootsValues ++ [Value.integer node])) ∧ after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  have storage := callerGraphStorage_successors memory.storage
  have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentRead
  have rootsOwned := treeFieldRegistry_readOwner (role := .rootChildren) storage.core.fields (by decide) rootsRead
  cases run with
  | @register succState predState dfsState afterState succCell predCell childCell intervalCell succ pred operands dfs lnf =>
    have first := sourceJointCallerMemory_graphMutation memory (Or.inl rfl) (.freshEmpty succ)
    have f1 := sourceGraphCellStore_ownedTreeFrame memory.storage.core.live memory.storage.successors.owned succ
    have second := sourceJointCallerMemory_graphMutation first (Or.inr rfl) (.freshEmpty pred)
    have f2 := sourceGraphCellStore_ownedTreeFrame first.storage.core.live first.storage.predecessors.owned pred
    have graphFrame := nodeClock_ownedTreeFrame_trans f1 f2
    have childCurrent := nodeClock_childrenData_frame storage.core.children childrenView graphFrame
    have treeCurrent : ∃ entries order, predState.heap layout.dfs.tree = some (.attributes entries order) := by
      obtain ⟨entries,order,typed⟩ := treeTyped
      exact ⟨entries,order,(graphFrame _ .treeAttributes storage.core.fields.owned rfl).1.trans typed⟩
    have rootCurrent := (ownedTreeFrame_attribute graphFrame storage.core.fields.owned "virtual_root").trans rootRead
    have parentCurrent := (ownedTreeFrame_attribute graphFrame storage.core.fields.owned "pred").trans parentRead
    have rootsCurrent := (ownedTreeFrame_attribute graphFrame storage.core.fields.owned "root_succ").trans rootsRead
    have data := sourceAddNodeDfs_treeData (callerGraphStorage_successors second.storage) treeCurrent rootCurrent parentCurrent rootsCurrent
      ((graphFrame _ .parentDictionary parentOwned rfl).1.trans parentTyped)
      ((graphFrame _ .rootChildren rootsOwned rfl).1.trans rootsTyped) childCurrent childAbsent parentAbsent rootData dfs
    have dfsMemory := sourceJointCallerMemory_dfsAddNode second dfs
    have tailFrame := sourceLnfOutsideFrame_ownedTree
      (sourceLnfMaintainedWriteHistory_result dfsMemory.storage dfsMemory.lnf (sourceLnfAddNodeRun_history dfsMemory.lnf lnf)).2.2
    have parentAtDfs : readAttribute dfsState.heap (.reference layout.dfs.tree) "pred" = some (.reference parents) := by
      simpa only [readAttribute,data.2.2.2] using parentCurrent
    have rootsAtDfs : readAttribute dfsState.heap (.reference layout.dfs.tree) "root_succ" = some (.reference roots) := by
      simpa only [readAttribute,data.2.2.2] using rootsCurrent
    have dfsParentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) dfsMemory.storage.core.fields (by decide) parentAtDfs
    have dfsRootsOwned := treeFieldRegistry_readOwner (role := .rootChildren) dfsMemory.storage.core.fields (by decide) rootsAtDfs
    exact ⟨nodeClock_childrenData_frame dfsMemory.storage.core.children data.1 tailFrame,
      (tailFrame _ .parentDictionary dfsParentOwned rfl).1.trans data.2.1,
      (tailFrame _ .rootChildren dfsRootsOwned rfl).1.trans data.2.2.1,
      (tailFrame _ .treeAttributes dfsMemory.storage.core.fields.owned rfl).1.trans
        (data.2.2.2.trans (graphFrame _ .treeAttributes storage.core.fields.owned rfl).1)⟩

theorem sourceCallerInsertionCleanupRun_treeData {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {parents roots : Nat}
    {node root : Int} {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues rootsValues : List Value}
    (memory : SourceJointCallerMemory before layout)
    (treeTyped : ∃ entries order, before.heap layout.dfs.tree = some (.attributes entries order))
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root))
    (parentRead : readAttribute before.heap (.reference layout.dfs.tree) "pred" = some (.reference parents))
    (rootsRead : readAttribute before.heap (.reference layout.dfs.tree) "root_succ" = some (.reference roots))
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (rootsTyped : before.heap roots = some (.array (rootsValues ++ [Value.integer node])))
    (childrenView : SnapshotDictionaryLists before.heap layout.dfs.successors childData childOrder)
    (differentNode : node ≠ root) (rootData : childData root = some rootValues)
    (rootAbsent : Value.integer node ∉ rootsValues)
    (run : SourceCallerInsertionCleanupRun layout node before after) :
    SnapshotDictionaryLists after.heap layout.dfs.successors
      (snapshotListDataSet (fun current => if current = node then none else childData current) root (rootValues.erase (.integer node))) (childOrder.erase node) ∧
      after.heap parents = some (.dictionary (fun current => if current = node then none else parentData current) (parentOrder.erase node)) ∧
      after.heap roots = some (.array rootsValues) ∧ after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  have storage := callerGraphStorage_successors memory.storage
  have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentRead
  have rootsOwned := treeFieldRegistry_readOwner (role := .rootChildren) storage.core.fields (by decide) rootsRead
  cases run with
  | @cleanup succHeap predHeap dfsState afterState succ pred operands dfs lnf =>
    have first := sourceJointCallerMemory_graphMutation memory (Or.inl rfl) (.deleteKey succ)
    have f1 := nodeClock_delete_treeFrame memory.storage.successors.owned rfl succ
    have second := sourceJointCallerMemory_graphMutation (before := ⟨_,before.owners⟩) first (Or.inr rfl) (.deleteKey pred)
    have f2 := nodeClock_delete_treeFrame (before := ⟨_,before.owners⟩) first.storage.predecessors.owned rfl pred
    have graphFrame := nodeClock_ownedTreeFrame_trans f1 f2
    have childCurrent := nodeClock_childrenData_frame storage.core.children childrenView graphFrame
    have treeCurrent : ∃ entries order, predHeap layout.dfs.tree = some (.attributes entries order) := by
      obtain ⟨entries,order,typed⟩ := treeTyped
      exact ⟨entries,order,(graphFrame _ .treeAttributes storage.core.fields.owned rfl).1.trans typed⟩
    have rootCurrent := (ownedTreeFrame_attribute graphFrame storage.core.fields.owned "virtual_root").trans rootRead
    have parentCurrent := (ownedTreeFrame_attribute graphFrame storage.core.fields.owned "pred").trans parentRead
    have rootsCurrent := (ownedTreeFrame_attribute graphFrame storage.core.fields.owned "root_succ").trans rootsRead
    have data := sourceRemoveNodeDfs_treeData (callerGraphStorage_successors second.storage) treeCurrent rootCurrent parentCurrent rootsCurrent
      ((graphFrame _ .parentDictionary parentOwned rfl).1.trans parentTyped)
      ((graphFrame _ .rootChildren rootsOwned rfl).1.trans rootsTyped) childCurrent differentNode rootData rootAbsent dfs
    have dfsMemory := sourceJointCallerMemory_dfsRemoveNode (before := ⟨_,before.owners⟩) second dfs
    have tailFrame := sourceLnfOutsideFrame_ownedTree
      (sourceLnfMaintainedWriteHistory_result dfsMemory.storage dfsMemory.lnf (sourceLnfRemoveNodeCallRun_history dfsMemory.lnf lnf)).2.2
    have parentAtDfs : readAttribute dfsState.heap (.reference layout.dfs.tree) "pred" = some (.reference parents) := by
      simpa only [readAttribute,data.2.2.2] using parentCurrent
    have rootsAtDfs : readAttribute dfsState.heap (.reference layout.dfs.tree) "root_succ" = some (.reference roots) := by
      simpa only [readAttribute,data.2.2.2] using rootsCurrent
    have dfsParentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) dfsMemory.storage.core.fields (by decide) parentAtDfs
    have dfsRootsOwned := treeFieldRegistry_readOwner (role := .rootChildren) dfsMemory.storage.core.fields (by decide) rootsAtDfs
    exact ⟨nodeClock_childrenData_frame dfsMemory.storage.core.children data.1 tailFrame,
      (tailFrame _ .parentDictionary dfsParentOwned rfl).1.trans data.2.1,
      (tailFrame _ .rootChildren dfsRootsOwned rfl).1.trans data.2.2.1,
      (tailFrame _ .treeAttributes dfsMemory.storage.core.fields.owned rfl).1.trans
        (data.2.2.2.trans (graphFrame _ .treeAttributes storage.core.fields.owned rfl).1)⟩

end LNF.Reducible.DfsD3
