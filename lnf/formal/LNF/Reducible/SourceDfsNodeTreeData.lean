module

public import LNF.Reducible.SourceNodeClockTreeFrames

public section

/-! Complete SAME default DFS node methods derive Tree payload effects across
    virtual edges and every clock tail. Clock values and caller restore
    composition are separate obligations, never supplied as output certificates. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceAddNodeDfs_treeData {before after : OwnedHeap} {tree children intervals reverse graph cell intervalCell parents roots : Nat}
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
    (childAbsent : childData node = none) (parentAbsent : parentData node = none)
    (rootData : childData root = some rootValues)
    (run : SourceAddNodeDfsRun tree children intervals reverse node cell intervalCell before after) :
    SnapshotDictionaryLists after.heap children
      (snapshotListDataSet (snapshotListDataSet childData node []) root (rootValues ++ [.integer node])) (childOrder ++ [node]) ∧
      after.heap parents = some (.dictionary (fun current => if current = node then some (.integer root) else parentData current) (parentOrder ++ [node])) ∧
      after.heap roots = some (.array (rootsValues ++ [Value.integer node])) ∧ after.heap tree = before.heap tree := by
  cases run with
  | @add nodeAdded intervalled edgeHeap firstReverse secondReverse slotted afterHeap edgeRoot intervalRoot augmentedRoot rhsRoot lhsRoot time oldEnd finalStamp initialCell augmentedCell finalCell treeNode edgeArgument edge intervalRootRead initialLookup initialEnd interval first second augmentedRootRead augmentedLookup augmentedEnd slot rhsRootRead lhsRootRead finalLookup finalEnd last =>
    have nodeData := sourceTreeAddNode_data storage treeTyped rootRead parentRead rootsRead parentTyped rootsTyped childrenView childAbsent parentAbsent rootData treeNode
    have nodeStorage := sourceTreeAddNode_maintained storage treeNode
    have rootAtNode : readAttribute nodeAdded.heap (.reference tree) "virtual_root" = some (.integer root) := by
      simpa only [readAttribute,nodeData.2.2.2] using rootRead
    have rootEqual : edgeRoot = root := Value.integer.inj (Option.some.inj (edgeArgument.symm.trans rootAtNode))
    subst edgeRoot
    have parentAtNode : readAttribute nodeAdded.heap (.reference tree) "pred" = some (.reference parents) := by
      simpa only [readAttribute,nodeData.2.2.2] using parentRead
    have rootsAtNode : readAttribute nodeAdded.heap (.reference tree) "root_succ" = some (.reference roots) := by
      simpa only [readAttribute,nodeData.2.2.2] using rootsRead
    have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) nodeStorage.core.fields (by decide) parentAtNode
    have edgeFrame := nodeClock_virtualAdd_nonrootFrame nodeStorage edge
    have edgeChildren := snapshotDictionaryLists_region
      (region := fun role => role.isTree = true ∧ role ≠ .rootChildren)
      nodeData.1 (childRegistry_dictionaryOwned nodeStorage.core.children) (by simp [StorageRole.isTree])
      (childRegistry_arrayRegistry nodeStorage.core.children) (fun _ => by simp [StorageRole.isTree]) edgeFrame
    have edgeParents := (edgeFrame parents .parentDictionary parentOwned (by simp [StorageRole.isTree])).1.trans nodeData.2.1
    have edgeRoots := sourceVirtualTreeAddEdge_rootValues rootsAtNode (nodeData.2.2.1.trans rootsTyped) edge
    have edgeTree : edgeHeap tree = nodeAdded.heap tree := (edgeFrame tree .treeAttributes nodeStorage.core.fields.owned (by simp [StorageRole.isTree])).1
    have edgeStorage := sourceTreeAddEdge_maintained nodeStorage edge
    obtain ⟨edgeClock⟩ := edgeStorage.core.clock
    have intervalOwned : nodeAdded.owners intervals = some .intervalDictionary := by
      have same : intervals = edgeClock.intervalAddress := Value.reference.inj edgeClock.intervalReference
      simpa [same] using edgeClock.intervalOwned
    have f1 := nodeClock_intervalStore_treeFrame edgeStorage.core.live intervalOwned interval
    have interStorage := maintainedStorage_intervalStore edgeStorage interval
    have f2 := nodeClock_reverseWrite_treeFrame interStorage first
    have firstStorage := maintainedHistory_projection interStorage (sourceReverseWrite_history interStorage first)
    have f3 := nodeClock_reverseWrite_treeFrame firstStorage second
    have secondStorage := maintainedHistory_projection firstStorage (sourceReverseWrite_history firstStorage second)
    obtain ⟨clock⟩ := secondStorage.core.clock
    obtain ⟨address,reference,owned⟩ := clock.cellsOwned _ _ augmentedLookup
    rw [reference] at slot
    have f4 := ownedTreeFrame_ofHeapFrame (arraySet_foreign_frame owned rfl slot)
    have f5 := nodeClock_reverseWrite_treeFrame (maintainedStorage_array secondStorage (arraySet_mutation slot)) last
    have tailFrame := nodeClock_ownedTreeFrame_trans f1 (nodeClock_ownedTreeFrame_trans f2
      (nodeClock_ownedTreeFrame_trans f3 (nodeClock_ownedTreeFrame_trans f4 f5)))
    have parentAtEdge : readAttribute edgeHeap (.reference tree) "pred" = some (.reference parents) := by
      simpa only [readAttribute,edgeTree] using parentAtNode
    have rootsAtEdge : readAttribute edgeHeap (.reference tree) "root_succ" = some (.reference roots) := by
      simpa only [readAttribute,edgeTree] using rootsAtNode
    have edgeParentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) edgeStorage.core.fields (by decide) parentAtEdge
    have edgeRootsOwned := treeFieldRegistry_readOwner (role := .rootChildren) edgeStorage.core.fields (by decide) rootsAtEdge
    exact ⟨nodeClock_childrenData_frame edgeStorage.core.children edgeChildren tailFrame,
      (tailFrame parents .parentDictionary edgeParentOwned rfl).1.trans edgeParents,
      (tailFrame roots .rootChildren edgeRootsOwned rfl).1.trans edgeRoots,
      (tailFrame tree .treeAttributes edgeStorage.core.fields.owned rfl).1.trans (edgeTree.trans nodeData.2.2.2)⟩

theorem sourceRemoveNodeDfs_treeData {before after : OwnedHeap} {tree children intervals reverse graph parents roots : Nat}
    {node root : Int} {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues rootsValues : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (treeTyped : ∃ entries order, before.heap tree = some (.attributes entries order))
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer root))
    (parentRead : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (rootsRead : readAttribute before.heap (.reference tree) "root_succ" = some (.reference roots))
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (rootsTyped : before.heap roots = some (.array (rootsValues ++ [Value.integer node])))
    (childrenView : SnapshotDictionaryLists before.heap children childData childOrder)
    (differentNode : node ≠ root) (rootData : childData root = some rootValues)
    (rootAbsent : Value.integer node ∉ rootsValues)
    (run : SourceRemoveNodeDfsRun tree children intervals reverse node before after) :
    SnapshotDictionaryLists after.heap children
      (snapshotListDataSet (fun current => if current = node then none else childData current) root (rootValues.erase (.integer node))) (childOrder.erase node) ∧
      after.heap parents = some (.dictionary (fun current => if current = node then none else parentData current) (parentOrder.erase node)) ∧
      after.heap roots = some (.array rootsValues) ∧ after.heap tree = before.heap tree := by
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
    have edgeRoots := sourceVirtualTreeRemoveEdge_freshRootValues rootsRead rootsTyped rootAbsent edge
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

end LNF.Reducible.DfsD3
