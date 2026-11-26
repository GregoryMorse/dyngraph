module

public import LNF.Reducible.SourceCallerTwoFreshClockRecovery

public section

/-! Actual default cleanup removes a present root edge at its CURRENT list
    position. No last-element or unchanged-after assumption is required. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceVirtualTreeRemoveEdge_presentRootValues {before after : Heap} {tree roots : Nat} {root node : Int} {values : List Value}
    (field : readAttribute before (.reference tree) "root_succ" = some (.reference roots))
    (typed : before roots = some (.array values)) (present : Value.integer node ∈ values)
    (run : SourceDefaultTreeRemoveEdgeRun before tree root node root after) :
    after roots = some (.array (values.erase (Value.integer node))) := by
  cases run with
  | returned body depthFalse checkFalse =>
    cases body with
    | virtualSkip header virtual rootRead notPresent =>
      have same := Option.some.inj (rootRead.symm.trans field)
      subst_vars
      simp [arrayContains,typed,present] at notPresent
    | virtualErase header virtual rootRead found erase =>
      have same := Option.some.inj (rootRead.symm.trans field)
      subst_vars
      simp only [arrayRemove,typed,ite_eq_left present] at erase
      rw [← Option.some.inj erase]
      exact replaceObject_at _ _ _
    | real header different => exact False.elim (different rfl)

theorem sourceRemoveNodeDfs_presentTreeData {before after : OwnedHeap} {tree children intervals reverse graph parents roots : Nat}
    {node root : Int} {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues rootsValues : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (treeTyped : ∃ entries order, before.heap tree = some (.attributes entries order))
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer root))
    (parentRead : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (rootsRead : readAttribute before.heap (.reference tree) "root_succ" = some (.reference roots))
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (rootsTyped : before.heap roots = some (.array rootsValues))
    (childrenView : SnapshotDictionaryLists before.heap children childData childOrder)
    (differentNode : node ≠ root) (rootData : childData root = some rootValues)
    (rootPresent : Value.integer node ∈ rootsValues)
    (run : SourceRemoveNodeDfsRun tree children intervals reverse node before after) :
    SnapshotDictionaryLists after.heap children
      (snapshotListDataSet (fun current => if current = node then none else childData current) root (rootValues.erase (.integer node))) (childOrder.erase node) ∧
      after.heap parents = some (.dictionary (fun current => if current = node then none else parentData current) (parentOrder.erase node)) ∧
      after.heap roots = some (.array (rootsValues.erase (.integer node))) ∧ after.heap tree = before.heap tree := by
  cases run with
  | @remove edgeHeap nodeRemoved loopHeap firstDeleted secondDeleted afterHeap edgeRoot limitRoot firstRoot secondRoot startEnd limitEnd firstEnd secondEnd startCell limitCell firstCell secondCell edgeArgument edge treeNode startLookup startRead limitRootRead limitLookup limitRead loop firstRootRead firstLookup firstRead firstDelete secondRootRead secondLookup secondRead secondDelete intervalDelete =>
    have rootEqual : edgeRoot = root := Value.integer.inj (Option.some.inj (edgeArgument.symm.trans rootRead))
    subst edgeRoot
    have edgeFrame := nodeClock_virtualRemove_nonrootFrame storage edge
    have edgeChildren := snapshotDictionaryLists_region
      (region := fun role => role.isTree = true ∧ role ≠ .rootChildren)
      childrenView (childRegistry_dictionaryOwned storage.core.children) (by simp [StorageRole.isTree])
      (childRegistry_arrayRegistry storage.core.children) (fun _ => by simp [StorageRole.isTree]) edgeFrame
    have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentRead
    have edgeParents := (edgeFrame parents .parentDictionary parentOwned (by simp [StorageRole.isTree])).1.trans parentTyped
    have edgeRoots := sourceVirtualTreeRemoveEdge_presentRootValues rootsRead rootsTyped rootPresent edge
    have edgeTree : edgeHeap tree = before.heap tree := (edgeFrame tree .treeAttributes storage.core.fields.owned (by simp [StorageRole.isTree])).1
    have edgeStorage := sourceTreeRemoveEdge_maintained storage edge
    have treeAtEdge : ∃ entries order, edgeHeap tree = some (.attributes entries order) := by
      obtain ⟨entries,order,typed⟩ := treeTyped
      exact ⟨entries,order,edgeTree.trans typed⟩
    have rootAtEdge : readAttribute edgeHeap (.reference tree) "virtual_root" = some (.integer root) := by
      simpa only [readAttribute,edgeTree] using rootRead
    have parentAtEdge : readAttribute edgeHeap (.reference tree) "pred" = some (.reference parents) := by
      simpa only [readAttribute,edgeTree] using parentRead
    have rootsAtEdge : readAttribute edgeHeap (.reference tree) "root_succ" = some (.reference roots) := by
      simpa only [readAttribute,edgeTree] using rootsRead
    have nodeData := sourceTreeRemoveNode_data edgeStorage treeAtEdge rootAtEdge parentAtEdge rootsAtEdge
      edgeParents edgeRoots edgeChildren differentNode rootData treeNode
    have nodeStorage := sourceTreeRemoveNode_maintained edgeStorage treeNode
    have f1 := nodeClock_removeRange_treeFrame nodeStorage loop
    have loopStorage := maintainedHistory_projection nodeStorage (sourceRemoveNodeRangeLoop_history nodeStorage loop)
    obtain ⟨loopClock⟩ := loopStorage.core.clock
    have reverseOwned : nodeRemoved.owners reverse = some .reverseDictionary := by
      have same : reverse = loopClock.reverseAddress := Value.reference.inj loopClock.reverseReference
      simpa [same] using loopClock.reverseOwned
    have f2 := nodeClock_delete_treeFrame (before := ⟨loopHeap,nodeRemoved.owners⟩) reverseOwned rfl firstDelete
    have firstStorage := maintainedHistory_projection loopStorage (sourceReverseDelete_history loopStorage firstDelete)
    have f3 := nodeClock_delete_treeFrame (before := ⟨firstDeleted,nodeRemoved.owners⟩) reverseOwned rfl secondDelete
    have secondStorage := maintainedHistory_projection firstStorage (sourceReverseDelete_history firstStorage secondDelete)
    obtain ⟨clock⟩ := secondStorage.core.clock
    have intervalOwned : nodeRemoved.owners intervals = some .intervalDictionary := by
      have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
      simpa [same] using clock.intervalOwned
    have f4 := nodeClock_delete_treeFrame (before := ⟨secondDeleted,nodeRemoved.owners⟩) intervalOwned rfl intervalDelete
    have tailFrame := nodeClock_ownedTreeFrame_trans f1 (nodeClock_ownedTreeFrame_trans f2 (nodeClock_ownedTreeFrame_trans f3 f4))
    have parentAtNode : readAttribute nodeRemoved.heap (.reference tree) "pred" = some (.reference parents) := by
      simpa only [readAttribute,nodeData.2.2.2] using parentAtEdge
    have rootsAtNode : readAttribute nodeRemoved.heap (.reference tree) "root_succ" = some (.reference roots) := by
      simpa only [readAttribute,nodeData.2.2.2] using rootsAtEdge
    have nodeParentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) nodeStorage.core.fields (by decide) parentAtNode
    have nodeRootsOwned := treeFieldRegistry_readOwner (role := .rootChildren) nodeStorage.core.fields (by decide) rootsAtNode
    exact ⟨nodeClock_childrenData_frame nodeStorage.core.children nodeData.1 tailFrame,
      (tailFrame parents .parentDictionary nodeParentOwned rfl).1.trans nodeData.2.1,
      (tailFrame roots .rootChildren nodeRootsOwned rfl).1.trans (nodeData.2.2.1.trans edgeRoots),
      (tailFrame tree .treeAttributes nodeStorage.core.fields.owned rfl).1.trans (nodeData.2.2.2.trans edgeTree)⟩


theorem sourceCallerInsertionCleanupRun_presentTreeData {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {parents roots : Nat}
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
    (differentNode : node ≠ root) (rootData : childData root = some rootValues)
    (rootPresent : Value.integer node ∈ rootsValues)
    (run : SourceCallerInsertionCleanupRun layout node before after) :
    SnapshotDictionaryLists after.heap layout.dfs.successors
      (snapshotListDataSet (fun current => if current = node then none else childData current) root (rootValues.erase (.integer node))) (childOrder.erase node) ∧
      after.heap parents = some (.dictionary (fun current => if current = node then none else parentData current) (parentOrder.erase node)) ∧
      after.heap roots = some (.array (rootsValues.erase (.integer node))) ∧ after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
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
    have data := sourceRemoveNodeDfs_presentTreeData (callerGraphStorage_successors second.storage) treeCurrent rootCurrent parentCurrent rootsCurrent
      ((graphFrame _ .parentDictionary parentOwned rfl).1.trans parentTyped)
      ((graphFrame _ .rootChildren rootsOwned rfl).1.trans rootsTyped) childCurrent differentNode rootData rootPresent dfs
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
