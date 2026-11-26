module

public import LNF.Reducible.SourceDfsNodeTreeData
public import LNF.Reducible.SourceCallerRootDfsCore

public section

/-! Graph-independent payload prerequisites for actual init_dfs_with_root,
which executes before either caller graph dictionary exists. Ordinary core
ownership and BEFORE payloads suffice; no dummy graph or AFTER certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerDictionaryWrite_attributes {heap after : Heap} {receiver : Value}
    {key : Int} {value : Value} {address : Nat} {entries : String → Option Value}
    {order : List String} (typed : heap address = some (.attributes entries order))
    (run : dictionaryWrite heap receiver key value = some after) : after address = heap address := by
  cases receiver <;> simp [dictionaryWrite] at run
  rename_i target
  cases read : heap target <;> simp [read] at run
  rename_i object
  cases object <;> simp at run
  cases run
  apply replaceObject_other
  intro same
  subst target
  rw [typed] at read
  cases read

theorem sourceCallerTreeAddNode_data {before after : OwnedHeap} {tree children intervals reverse cell parents roots : Nat}
    {node root : Int} {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues rootsValues : List Value}
    (storage : BackendStorageCore before tree children intervals reverse)
    (treeTyped : ∃ entries order, before.heap tree = some (.attributes entries order))
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer root))
    (parentRead : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (rootsRead : readAttribute before.heap (.reference tree) "root_succ" = some (.reference roots))
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (rootsTyped : before.heap roots = some (.array rootsValues))
    (childrenView : SnapshotDictionaryLists before.heap children childData childOrder)
    (childAbsent : childData node = none) (parentAbsent : parentData node = none)
    (rootData : childData root = some rootValues)
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    SnapshotDictionaryLists after.heap children
      (snapshotListDataSet (snapshotListDataSet childData node []) root (rootValues ++ [.integer node])) (childOrder ++ [node]) ∧
      after.heap parents = some (.dictionary (fun current => if current = node then some (.integer root) else parentData current) (parentOrder ++ [node])) ∧
      after.heap roots = before.heap roots ∧ after.heap tree = before.heap tree := by
  obtain ⟨attributes,attributeOrder,typedTree⟩ := treeTyped
  have parentsOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.fields (by decide) parentRead
  have rootsOwned := treeFieldRegistry_readOwner (role := .rootChildren) storage.fields (by decide) rootsRead
  have dictionaryDifferent : children ≠ parents := storage_roles_separate before.owners children parents _ _
    (childRegistry_dictionaryOwned storage.children) parentsOwned (by decide)
  have nodeDifferent : node ≠ root := by intro same; rw [same,rootData] at childAbsent; cases childAbsent
  cases run with
  | @add allocated childHeap parentHeap afterHeap rhsRoot appendRoot rootChildren actualParents allocate actualRoot childField childAssign actualParent parentAssign depthFalse successors rootAgain rootList append checkFalse =>
    have allocation := allocateOwned_existingObjects allocate
    have actualRootRead := (existingObjects_attribute allocation typedTree "virtual_root").trans rootRead
    have rootEqual : rhsRoot = .integer root := Option.some.inj (actualRoot.symm.trans actualRootRead)
    subst rhsRoot
    have actualParentRead := (dictionaryWrite_attribute_read _ _ _ _ _ _ _ childAssign).trans
      ((existingObjects_attribute allocation typedTree "pred").trans parentRead)
    have parentEqual : actualParents = parents := Value.reference.inj (Option.some.inj (actualParent.symm.trans actualParentRead))
    subst actualParents
    have initial := snapshotDictionaryLists_existingFrame childrenView allocation
    have stored := snapshotDictionaryLists_store initial (allocateOwned_new_role allocate).2 childAssign
    have keyAbsent : initial.entries node = none := (initial.absent node).mpr childAbsent
    have childView : SnapshotDictionaryLists childHeap children (snapshotListDataSet childData node []) (childOrder ++ [node]) := by
      simpa only [keyAbsent,ite_true] using stored
    have parentView := snapshotDictionaryLists_otherWrite childView dictionaryDifferent parentAssign
    have parentCurrent := (dictionaryWrite_addressFrame childAssign (Ne.symm dictionaryDifferent)).trans (allocation _ _ parentTyped)
    have parentResult := dictionaryWrite_dictionary childHeap parentHeap parents parentData parentOrder node (.integer root)
      (parentCurrent.trans parentTyped) parentAssign
    simp only [parentAbsent,ite_eq_left] at parentResult
    have childRun : OwnedArrayStoreRun before (.reference children) node cell (.childList node) [] ⟨childHeap,allocated.owners⟩ := .store allocate childAssign
    have childStorage := backendCore_childStore storage childRun
    have parentOwnerCurrent := treeFieldRegistry_readOwner (role := .parentDictionary) childStorage.fields (by decide) actualParent
    have parentStorage := backendCore_otherDictionary childStorage (parentCurrent.trans parentTyped) parentOwnerCurrent
      (by simp) (by intro key; simp) (by simp)
      (by simpa [dictionaryWrite,parentCurrent.trans parentTyped] using parentAssign.symm)
    have currentRootRead := (dictionaryWrite_attribute_read _ _ _ _ _ _ _ parentAssign).trans
      ((dictionaryWrite_attribute_read _ _ _ _ _ _ _ childAssign).trans actualRootRead)
    have appendRootEqual : appendRoot = .integer root := Option.some.inj (rootAgain.symm.trans currentRootRead)
    subst appendRoot
    have currentRootData : snapshotListDataSet childData node [] root = some rootValues := by
      simpa only [snapshotListDataSet,Ne.symm nodeDifferent,ite_false] using rootData
    obtain ⟨rootCell,rootCellRead,rootCellTyped⟩ := snapshotDictionaryLists_dataRead parentView currentRootData
    have rootChildrenEqual : rootChildren = .reference rootCell := Option.some.inj (rootList.symm.trans rootCellRead)
    subst rootChildren
    have finalChild := snapshotChildLists_append parentStorage.children parentView currentRootData rootCellRead append
    have finalParents := arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _ parentResult
    have rootsCurrent := (dictionaryWrite_array_frame ((dictionaryWrite_array_frame ((allocation _ _ rootsTyped).trans rootsTyped) childAssign).trans
      ((allocation _ _ rootsTyped).trans rootsTyped)) parentAssign).trans (dictionaryWrite_array_frame ((allocation _ _ rootsTyped).trans rootsTyped) childAssign)
    have rootsInParent : parentHeap roots = some (.array rootsValues) := rootsCurrent.trans ((allocation _ _ rootsTyped).trans rootsTyped)
    obtain ⟨actualRootCell,values,reference,rootCellOwned,array⟩ := parentStorage.children.cells root (.reference rootCell) rootCellRead
    have cellEqual : rootCell = actualRootCell := Value.reference.inj reference
    rw [← cellEqual] at rootCellOwned
    have currentRootsOwned := (allocateOwned_old_frame storage.live rootsOwned allocate).2.trans rootsOwned
    have different : roots ≠ rootCell := storage_roles_separate allocated.owners roots rootCell _ _ currentRootsOwned rootCellOwned (by intro equal; cases equal)
    have appendResult : afterHeap = replaceObject parentHeap rootCell (.array (rootValues ++ [.integer node])) := by
      simpa only [arrayAppend,rootCellTyped,Option.some.injEq] using append.symm
    have finalRoots : afterHeap roots = parentHeap roots := by rw [appendResult]; exact replaceObject_other _ _ _ _ different
    have treeAtParent : parentHeap tree = before.heap tree :=
      (sourceCallerDictionaryWrite_attributes (by
        exact (sourceCallerDictionaryWrite_attributes ((allocation _ _ typedTree).trans typedTree) childAssign).trans
          ((allocation _ _ typedTree).trans typedTree)) parentAssign).trans
        ((sourceCallerDictionaryWrite_attributes ((allocation _ _ typedTree).trans typedTree) childAssign).trans (allocation _ _ typedTree))
    have treeFrame : afterHeap tree = before.heap tree :=
      (arrayMutation_attributes _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _
        (treeAtParent.trans typedTree)).trans treeAtParent
    exact ⟨finalChild,finalParents.trans parentResult,finalRoots.trans (rootsCurrent.trans (allocation _ _ rootsTyped)),treeFrame⟩


theorem sourceCallerVirtualTreeAddEdge_core {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse : Nat} {root node : Int}
    (core : BackendStorageCore before tree children intervals reverse)
    (run : SourceDefaultTreeAddEdgeRun before.heap tree root node root after) :
    BackendStorageCore ⟨after,before.owners⟩ tree children intervals reverse := by
  cases run with
  | virtualReturn header virtual rootRead append =>
    obtain ⟨address,reference,owned⟩ := core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
    rw [reference] at append
    exact backendCore_array core (arrayAppend_mutation _ _ _ _ append)
  | realReturn different body depthFalse checkFalse => exact False.elim (different rfl)

theorem sourceCallerVirtualTreeAddEdge_nonrootFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse : Nat} {root node : Int}
    (storage : BackendStorageCore before tree children intervals reverse)
    (run : SourceDefaultTreeAddEdgeRun before.heap tree root node root after) :
    StoredRegionFrame before ⟨after,before.owners⟩ (fun role => role.isTree = true ∧ role ≠ .rootChildren) := by
  cases run with
  | virtualReturn header virtual rootRead append =>
    obtain ⟨address,reference,owned⟩ := storage.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
    rw [reference] at append
    have actual := append
    cases typed : before.heap address <;> simp [arrayAppend,typed] at append
    rename_i object
    cases object <;> try simp at append
    exact storedRegionFrame_ofRole (arrayAppend_roleFrame typed owned actual) (fun _ member => member.2)
  | realReturn different body depthFalse checkFalse => exact False.elim (different rfl)

theorem sourceCallerReverseWrite_treeFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse : Nat}
    {key : Int} {value : Value} (storage : BackendStorageCore before tree children intervals reverse)
    (run : dictionaryWrite before.heap (.reference reverse) key value = some after) : OwnedTreeFrame before ⟨after,before.owners⟩ := by
  obtain ⟨clock⟩ := storage.clock
  have same : reverse = clock.reverseAddress := Value.reference.inj clock.reverseReference
  have owned : before.owners reverse = some .reverseDictionary := by simpa [same] using clock.reverseOwned
  exact ownedTreeFrame_ofHeapFrame (dictionaryWrite_foreign_frame owned rfl run)


theorem sourceCallerAddNodeDfs_treeData {before after : OwnedHeap} {tree children intervals reverse cell intervalCell parents roots : Nat}
    {node root : Int} {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues rootsValues : List Value}
    (storage : BackendStorageCore before tree children intervals reverse)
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
    have nodeData := sourceCallerTreeAddNode_data storage treeTyped rootRead parentRead rootsRead parentTyped rootsTyped childrenView childAbsent parentAbsent rootData treeNode
    have nodeStorage := (sourceCallerTreeAddNode_coreFrame storage treeNode).1
    have rootAtNode : readAttribute nodeAdded.heap (.reference tree) "virtual_root" = some (.integer root) := by
      simpa only [readAttribute,nodeData.2.2.2] using rootRead
    have rootEqual : edgeRoot = root := Value.integer.inj (Option.some.inj (edgeArgument.symm.trans rootAtNode))
    subst edgeRoot
    have parentAtNode : readAttribute nodeAdded.heap (.reference tree) "pred" = some (.reference parents) := by
      simpa only [readAttribute,nodeData.2.2.2] using parentRead
    have rootsAtNode : readAttribute nodeAdded.heap (.reference tree) "root_succ" = some (.reference roots) := by
      simpa only [readAttribute,nodeData.2.2.2] using rootsRead
    have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) nodeStorage.fields (by decide) parentAtNode
    have edgeFrame := sourceCallerVirtualTreeAddEdge_nonrootFrame nodeStorage edge
    have edgeChildren := snapshotDictionaryLists_region
      (region := fun role => role.isTree = true ∧ role ≠ .rootChildren)
      nodeData.1 (childRegistry_dictionaryOwned nodeStorage.children) (by simp [StorageRole.isTree])
      (childRegistry_arrayRegistry nodeStorage.children) (fun _ => by simp [StorageRole.isTree]) edgeFrame
    have edgeParents := (edgeFrame parents .parentDictionary parentOwned (by simp [StorageRole.isTree])).1.trans nodeData.2.1
    have edgeRoots := sourceVirtualTreeAddEdge_rootValues rootsAtNode (nodeData.2.2.1.trans rootsTyped) edge
    have edgeTree : edgeHeap tree = nodeAdded.heap tree := (edgeFrame tree .treeAttributes nodeStorage.fields.owned (by simp [StorageRole.isTree])).1
    have edgeStorage := sourceCallerVirtualTreeAddEdge_core nodeStorage edge
    obtain ⟨edgeClock⟩ := edgeStorage.clock
    have intervalOwned : nodeAdded.owners intervals = some .intervalDictionary := by
      have same : intervals = edgeClock.intervalAddress := Value.reference.inj edgeClock.intervalReference
      simpa [same] using edgeClock.intervalOwned
    have f1 := nodeClock_intervalStore_treeFrame edgeStorage.live intervalOwned interval
    have interStorage := backendCore_intervalStore edgeStorage interval
    have f2 := sourceCallerReverseWrite_treeFrame interStorage first
    have firstStorage := (sourceCallerReverseWrite_coreFrame interStorage first).1
    have f3 := sourceCallerReverseWrite_treeFrame firstStorage second
    have secondStorage := (sourceCallerReverseWrite_coreFrame firstStorage second).1
    obtain ⟨clock⟩ := secondStorage.clock
    obtain ⟨address,reference,owned⟩ := clock.cellsOwned _ _ augmentedLookup
    rw [reference] at slot
    have f4 := ownedTreeFrame_ofHeapFrame (arraySet_foreign_frame owned rfl slot)
    have f5 := sourceCallerReverseWrite_treeFrame (backendCore_array secondStorage (arraySet_mutation slot)) last
    have tailFrame := nodeClock_ownedTreeFrame_trans f1 (nodeClock_ownedTreeFrame_trans f2
      (nodeClock_ownedTreeFrame_trans f3 (nodeClock_ownedTreeFrame_trans f4 f5)))
    have parentAtEdge : readAttribute edgeHeap (.reference tree) "pred" = some (.reference parents) := by
      simpa only [readAttribute,edgeTree] using parentAtNode
    have rootsAtEdge : readAttribute edgeHeap (.reference tree) "root_succ" = some (.reference roots) := by
      simpa only [readAttribute,edgeTree] using rootsAtNode
    have edgeParentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) edgeStorage.fields (by decide) parentAtEdge
    have edgeRootsOwned := treeFieldRegistry_readOwner (role := .rootChildren) edgeStorage.fields (by decide) rootsAtEdge
    exact ⟨nodeClock_childrenData_frame edgeStorage.children edgeChildren tailFrame,
      (tailFrame parents .parentDictionary edgeParentOwned rfl).1.trans edgeParents,
      (tailFrame roots .rootChildren edgeRootsOwned rfl).1.trans edgeRoots,
      (tailFrame tree .treeAttributes edgeStorage.fields.owned rfl).1.trans (edgeTree.trans nodeData.2.2.2)⟩

end LNF.Reducible.DfsD3
