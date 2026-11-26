module

public import LNF.Reducible.SourceTreeNodeRemoveData

public section

/-! Actual default Tree node-method inverse and virtual-edge root list
    effects. These are source METHOD content clauses, not whole DFS/caller
    recovery: clock tails, restored row transport and outer selection remain. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceTreeFreshNode_add_remove_data {before added after : OwnedHeap} {tree children intervals reverse graph cell parents roots : Nat}
    {node root : Int} {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues rootsValues : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (treeTyped : ∃ entries order, before.heap tree = some (.attributes entries order))
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (Value.integer root))
    (parentRead : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (rootsRead : readAttribute before.heap (.reference tree) "root_succ" = some (.reference roots))
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (rootsTyped : before.heap roots = some (.array rootsValues))
    (childrenView : SnapshotDictionaryLists before.heap children childData childOrder)
    (childAbsent : childData node = none) (parentAbsent : parentData node = none)
    (childOrderAbsent : node ∉ childOrder) (parentOrderAbsent : node ∉ parentOrder)
    (rootData : childData root = some rootValues) (rootAbsent : Value.integer node ∉ rootValues)
    (add : SourceDefaultTreeAddNodeRun tree children node cell before added)
    (remove : SourceDefaultTreeRemoveNodeRun tree children node added after) :
    SnapshotDictionaryLists after.heap children childData childOrder ∧ after.heap parents = before.heap parents ∧
      after.heap roots = before.heap roots ∧ after.heap tree = before.heap tree := by
  have addedData := sourceTreeAddNode_data storage treeTyped rootRead parentRead rootsRead parentTyped rootsTyped childrenView childAbsent parentAbsent rootData add
  have addedStorage := sourceTreeAddNode_maintained storage add
  obtain ⟨attributes,attributeOrder,typedTree⟩ := treeTyped
  have newTree : ∃ entries order, added.heap tree = some (.attributes entries order) := ⟨attributes,attributeOrder,addedData.2.2.2.trans typedTree⟩
  have newRoot : readAttribute added.heap (.reference tree) "virtual_root" = some (Value.integer root) := by
    simpa only [readAttribute,addedData.2.2.2] using rootRead
  have newParent : readAttribute added.heap (.reference tree) "pred" = some (.reference parents) := by
    simpa only [readAttribute,addedData.2.2.2] using parentRead
  have newRoots : readAttribute added.heap (.reference tree) "root_succ" = some (.reference roots) := by
    simpa only [readAttribute,addedData.2.2.2] using rootsRead
  have different : node ≠ root := by intro same; rw [same,rootData] at childAbsent; cases childAbsent
  have newRootData : snapshotListDataSet (snapshotListDataSet childData node []) root (rootValues ++ [Value.integer node]) root = some (rootValues ++ [Value.integer node]) := by
    simp [snapshotListDataSet]
  have removedData := sourceTreeRemoveNode_data addedStorage newTree newRoot newParent newRoots addedData.2.1
    (addedData.2.2.1.trans rootsTyped) addedData.1 different newRootData remove
  have childContent : snapshotListDataSet
      (fun current => if current = node then none else snapshotListDataSet (snapshotListDataSet childData node []) root (rootValues ++ [Value.integer node]) current)
      root ((rootValues ++ [Value.integer node]).erase (Value.integer node)) = childData := by
    funext current
    by_cases atRoot : current = root
    · subst current
      simp [snapshotListDataSet,list_append_erase_fresh rootAbsent,rootData]
    · by_cases atNode : current = node
      · subst current
        simp [snapshotListDataSet,different,childAbsent]
      · simp [snapshotListDataSet,atRoot,atNode]
  have parentContent : (fun current => if current = node then none else if current = node then some (Value.integer root) else parentData current) = parentData := by
    funext current
    by_cases same : current = node
    · subst current
      simp [parentAbsent]
    · simp [same]
  have finalChild : SnapshotDictionaryLists after.heap children childData childOrder := by
    simpa only [childContent,list_append_erase_fresh childOrderAbsent] using removedData.1
  have finalParent : after.heap parents = before.heap parents := by
    have result := removedData.2.1
    simp only [parentContent,list_append_erase_fresh parentOrderAbsent] at result
    exact result.trans parentTyped.symm
  exact ⟨finalChild,finalParent,removedData.2.2.1.trans addedData.2.2.1,removedData.2.2.2.trans addedData.2.2.2⟩

theorem sourceVirtualTreeAddEdge_rootValues {before : Heap} {after : Heap} {tree roots : Nat} {root node : Int} {values : List Value}
    (field : readAttribute before (.reference tree) "root_succ" = some (.reference roots))
    (typed : before roots = some (.array values))
    (run : SourceDefaultTreeAddEdgeRun before tree root node root after) : after roots = some (.array (values ++ [Value.integer node])) := by
  cases run with
  | virtualReturn header virtual rootRead append =>
    have same := Option.some.inj (rootRead.symm.trans field)
    subst_vars
    simp only [arrayAppend,typed,Option.some.injEq] at append
    rw [← append]
    exact replaceObject_at _ _ _
  | realReturn different body depthFalse checkFalse => exact False.elim (different rfl)

theorem sourceVirtualTreeRemoveEdge_freshRootValues {before : Heap} {after : Heap} {tree roots : Nat} {root node : Int} {values : List Value}
    (field : readAttribute before (.reference tree) "root_succ" = some (.reference roots))
    (typed : before roots = some (.array (values ++ [Value.integer node]))) (absent : Value.integer node ∉ values)
    (run : SourceDefaultTreeRemoveEdgeRun before tree root node root after) : after roots = some (.array values) := by
  cases run with
  | returned body depthFalse checkFalse =>
    cases body with
    | virtualSkip header virtual rootRead notPresent =>
      have same := Option.some.inj (rootRead.symm.trans field)
      subst_vars
      simp [arrayContains,typed] at notPresent
    | virtualErase header virtual rootRead present erase =>
      have same := Option.some.inj (rootRead.symm.trans field)
      subst_vars
      simp only [arrayRemove,typed] at erase
      split at erase
      · rw [← Option.some.inj erase]
        simpa only [list_append_erase_fresh absent] using replaceObject_at before roots (.array ((values ++ [Value.integer node]).erase (Value.integer node)))
      · cases erase
    | real header different => exact False.elim (different rfl)

theorem sourceJointCallerConstructor_freshTreeMethods_data {origin initialized before added after : OwnedHeap} {layout : SourceRedSeqStateLayout} {initialRoot : Int} {cell parents roots : Nat}
    {node root : Int} {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues rootsValues : List Value}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout initialRoot origin initialized)
    (updates : SourceJointCallerWholeInsertionHistory layout initialized before)
    (treeTyped : ∃ entries order, before.heap layout.dfs.tree = some (.attributes entries order))
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (Value.integer root))
    (parentRead : readAttribute before.heap (.reference layout.dfs.tree) "pred" = some (.reference parents))
    (rootsRead : readAttribute before.heap (.reference layout.dfs.tree) "root_succ" = some (.reference roots))
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (rootsTyped : before.heap roots = some (.array rootsValues))
    (childrenView : SnapshotDictionaryLists before.heap layout.dfs.successors childData childOrder)
    (childAbsent : childData node = none) (parentAbsent : parentData node = none)
    (childOrderAbsent : node ∉ childOrder) (parentOrderAbsent : node ∉ parentOrder)
    (rootData : childData root = some rootValues) (rootAbsent : Value.integer node ∉ rootValues)
    (add : SourceDefaultTreeAddNodeRun layout.dfs.tree layout.dfs.successors node cell before added)
    (remove : SourceDefaultTreeRemoveNodeRun layout.dfs.tree layout.dfs.successors node added after) :
    SnapshotDictionaryLists after.heap layout.dfs.successors childData childOrder ∧ after.heap parents = before.heap parents ∧
      after.heap roots = before.heap roots ∧ after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  have memory := sourceJointCallerConstructorWholeInsertion_current live init updates
  exact sourceTreeFreshNode_add_remove_data (callerGraphStorage_successors memory.storage)
    treeTyped rootRead parentRead rootsRead parentTyped rootsTyped childrenView childAbsent parentAbsent
    childOrderAbsent parentOrderAbsent rootData rootAbsent add remove

end LNF.Reducible.DfsD3
