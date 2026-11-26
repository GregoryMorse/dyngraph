module

public import LNF.Reducible.SourceDfsNodeTreeData

public section

/-! Actual complete DFS node add, paired caller edge/probe/restore/enabled
    mutable crosscheck/withdraw, then complete DFS node remove recover original
    Tree contents. This is the DFS/reject/DFS fragment: surrounding graph/LNF
    register/cleanup and outer endpoint guards remain explicit caller clauses. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem nodeTree_dictionaryLists_unique {heap : Heap} {dictionary : Nat}
    {one two : Int → Option (List Value)} {firstOrder secondOrder : List Int}
    (first : SnapshotDictionaryLists heap dictionary one firstOrder)
    (second : SnapshotDictionaryLists heap dictionary two secondOrder) : one = two ∧ firstOrder = secondOrder := by
  have orders := (Object.dictionary.inj (Option.some.inj (first.typed.symm.trans second.typed))).2
  refine ⟨?_,orders⟩
  funext key
  cases data : one key with
  | none => exact ((second.absent key).mp ((first.absent key).mpr data)).symm
  | some values =>
    cases other : two key with
    | none =>
      have missing := (first.absent key).mp ((second.absent key).mpr other)
      rw [data] at missing
      cases missing
    | some otherValues =>
      obtain ⟨cell,read,typed⟩ := snapshotDictionaryLists_dataRead first data
      obtain ⟨otherCell,otherRead,otherTyped⟩ := snapshotDictionaryLists_dataRead second other
      have same : cell = otherCell := Value.reference.inj (Option.some.inj (read.symm.trans otherRead))
      subst otherCell
      have equalValues := Object.array.inj (Option.some.inj (typed.symm.trans otherTyped))
      exact congrArg some equalValues

theorem sourceFreshDfsReject_treeData {before added inserted withdrawn after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture} {saved : DfsSnapshotPayload}
    {node root source target : Int} {childCell intervalCell parents roots : Nat}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value}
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
    (childOrderAbsent : node ∉ childOrder) (parentOrderAbsent : node ∉ parentOrder)
    (rootData : childData root = some rootValues)
    (rootChildAbsent : Value.integer node ∉ rootValues) (rootEdgeAbsent : Value.integer node ∉ rootsValues)
    (add : SourceAddNodeDfsRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse node childCell intervalCell before added)
    (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target added inserted)
    (rollback : SourceRedSeqInsertionRollbackRun layout capture source target saved inserted withdrawn)
    (remove : SourceRemoveNodeDfsRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse node withdrawn after) :
    SourceJointCallerMemory after layout ∧
      SnapshotDictionaryLists after.heap layout.dfs.successors childData childOrder ∧
      after.heap parents = before.heap parents ∧ after.heap roots = before.heap roots ∧
      after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  have addedData := sourceAddNodeDfs_treeData (callerGraphStorage_successors memory.storage) treeTyped rootRead parentRead rootsRead
    parentTyped rootsTyped childrenView childAbsent parentAbsent rootData add
  have addedMemory := sourceJointCallerMemory_dfsAddNode memory add
  have reads := sourceCallerEdgeRun_beforeDfsReads (sourceRedSeqInsertionRollbackRun_beforeReads rollback) insert
  have restored := sourceRedSeqInsertionRollbackRun_beforeEdgeData addedMemory reads insert rollback
  have childSame := nodeTree_dictionaryLists_unique reads.childrenData addedData.1
  have restoredChildren : SnapshotDictionaryLists withdrawn.heap layout.dfs.successors
      (snapshotListDataSet (snapshotListDataSet childData node []) root (rootValues ++ [Value.integer node])) (childOrder ++ [node]) := by
    simpa only [childSame.1,childSame.2] using restored.2.1.childrenData
  have treeSame : withdrawn.heap layout.dfs.tree = before.heap layout.dfs.tree := restored.2.2.1.trans addedData.2.2.2
  have withdrawnRoot : readAttribute withdrawn.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root) := by
    simpa only [readAttribute,treeSame] using rootRead
  have withdrawnParent : readAttribute withdrawn.heap (.reference layout.dfs.tree) "pred" = some (.reference parents) := by
    simpa only [readAttribute,treeSame] using parentRead
  have withdrawnRoots : readAttribute withdrawn.heap (.reference layout.dfs.tree) "root_succ" = some (.reference roots) := by
    simpa only [readAttribute,treeSame] using rootsRead
  have parentAtAdd : readAttribute added.heap (.reference layout.dfs.tree) "pred" = some (.reference parents) := by
    simpa only [readAttribute,addedData.2.2.2] using parentRead
  have rootsAtAdd : readAttribute added.heap (.reference layout.dfs.tree) "root_succ" = some (.reference roots) := by
    simpa only [readAttribute,addedData.2.2.2] using rootsRead
  obtain ⟨capturedParent,capturedParentRead,capturedParentTyped⟩ := reads.parentsData
  have parentEqual : capturedParent = parents := Value.reference.inj (Option.some.inj (capturedParentRead.symm.trans parentAtAdd))
  subst capturedParent
  have parentSame := Object.dictionary.inj (Option.some.inj (capturedParentTyped.symm.trans addedData.2.1))
  obtain ⟨restoredParent,restoredParentRead,restoredParentTyped⟩ := restored.2.1.parentsData
  have restoredParentEqual : restoredParent = parents := Value.reference.inj (Option.some.inj (restoredParentRead.symm.trans withdrawnParent))
  subst restoredParent
  have withdrawnParentData : withdrawn.heap parents = some (.dictionary
      (fun current => if current = node then some (Value.integer root) else parentData current) (parentOrder ++ [node])) := by
    simpa only [parentSame.1,parentSame.2] using restoredParentTyped
  obtain ⟨capturedRoots,capturedRootsRead,capturedRootsTyped⟩ := reads.rootsData
  have rootsEqual : capturedRoots = roots := Value.reference.inj (Option.some.inj (capturedRootsRead.symm.trans rootsAtAdd))
  subst capturedRoots
  have rootsSame := Object.array.inj (Option.some.inj (capturedRootsTyped.symm.trans addedData.2.2.1))
  obtain ⟨restoredRoots,restoredRootsRead,restoredRootsTyped⟩ := restored.2.1.rootsData
  have restoredRootsEqual : restoredRoots = roots := Value.reference.inj (Option.some.inj (restoredRootsRead.symm.trans withdrawnRoots))
  subst restoredRoots
  have withdrawnRootsData : withdrawn.heap roots = some (.array (rootsValues ++ [Value.integer node])) := by
    simpa only [rootsSame] using restoredRootsTyped
  have different : node ≠ root := by intro same; rw [same,rootData] at childAbsent; cases childAbsent
  have currentRootData : snapshotListDataSet (snapshotListDataSet childData node []) root (rootValues ++ [Value.integer node]) root = some (rootValues ++ [Value.integer node]) := by
    simp [snapshotListDataSet]
  have removed := sourceRemoveNodeDfs_treeData (callerGraphStorage_successors restored.1.storage) restored.2.1.treeTyped
    withdrawnRoot withdrawnParent withdrawnRoots withdrawnParentData withdrawnRootsData restoredChildren different currentRootData rootEdgeAbsent remove
  have childContent : snapshotListDataSet
      (fun current => if current = node then none else snapshotListDataSet (snapshotListDataSet childData node []) root (rootValues ++ [Value.integer node]) current)
      root ((rootValues ++ [Value.integer node]).erase (Value.integer node)) = childData := by
    funext current
    by_cases atRoot : current = root
    · subst current
      simp [snapshotListDataSet,list_append_erase_fresh rootChildAbsent,rootData]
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
  have finalChild : SnapshotDictionaryLists after.heap layout.dfs.successors childData childOrder := by
    simpa only [childContent,list_append_erase_fresh childOrderAbsent] using removed.1
  have finalParent : after.heap parents = before.heap parents := by
    have result := removed.2.1
    simp only [parentContent,list_append_erase_fresh parentOrderAbsent] at result
    exact result.trans parentTyped.symm
  exact ⟨sourceJointCallerMemory_dfsRemoveNode restored.1 remove,finalChild,finalParent,
    removed.2.2.1.trans rootsTyped.symm,removed.2.2.2.trans treeSame⟩

theorem sourceJointCallerConstructor_freshDfsReject_treeData {origin initialized before added inserted withdrawn after : OwnedHeap} {initialRoot : Int}
    {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture} {saved : DfsSnapshotPayload}
    {node root source target : Int} {childCell intervalCell parents roots : Nat}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues rootsValues : List Value}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout initialRoot origin initialized)
    (updates : SourceJointCallerWholeInsertionHistory layout initialized before)
    (treeTyped : ∃ entries order, before.heap layout.dfs.tree = some (.attributes entries order))
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root))
    (parentRead : readAttribute before.heap (.reference layout.dfs.tree) "pred" = some (.reference parents))
    (rootsRead : readAttribute before.heap (.reference layout.dfs.tree) "root_succ" = some (.reference roots))
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (rootsTyped : before.heap roots = some (.array rootsValues))
    (childrenView : SnapshotDictionaryLists before.heap layout.dfs.successors childData childOrder)
    (childAbsent : childData node = none) (parentAbsent : parentData node = none)
    (childOrderAbsent : node ∉ childOrder) (parentOrderAbsent : node ∉ parentOrder)
    (rootData : childData root = some rootValues)
    (rootChildAbsent : Value.integer node ∉ rootValues) (rootEdgeAbsent : Value.integer node ∉ rootsValues)
    (add : SourceAddNodeDfsRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse node childCell intervalCell before added)
    (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target added inserted)
    (rollback : SourceRedSeqInsertionRollbackRun layout capture source target saved inserted withdrawn)
    (remove : SourceRemoveNodeDfsRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse node withdrawn after) :
    SourceJointCallerMemory after layout ∧
      SnapshotDictionaryLists after.heap layout.dfs.successors childData childOrder ∧
      after.heap parents = before.heap parents ∧ after.heap roots = before.heap roots ∧
      after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  exact sourceFreshDfsReject_treeData (sourceJointCallerConstructorWholeInsertion_current live init updates)
    treeTyped rootRead parentRead rootsRead parentTyped rootsTyped childrenView childAbsent parentAbsent
    childOrderAbsent parentOrderAbsent rootData rootChildAbsent rootEdgeAbsent add insert rollback remove

end LNF.Reducible.DfsD3
