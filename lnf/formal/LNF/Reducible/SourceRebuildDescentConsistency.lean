module

public import LNF.Reducible.SourceTreeEdgeConsistency
import LNF.Reducible.SourceRebuildTupleContinuation
import LNF.Reducible.SourceRebuildTraversalGraph

public section

/-! Actual descent preserves partial native child/parent consistency through
    fresh node creation, edge insertion and both tuple pushes. BEFORE freshness
    is explicit; whole visited/pending derivation is a separate finite gap. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceTreeAddEdge_virtualRootRead {heap after : Heap}
    {tree : Nat} {source target root : Int}
    (run : SourceDefaultTreeAddEdgeRun heap tree source target root after) :
    readAttribute heap (.reference tree) "virtual_root" = some (.integer root) := by
  cases run with
  | virtualReturn header virtual rootRead append => exact header.rootRead
  | realReturn different body depthFalse checkFalse =>
    cases body with
    | virtualAppend header virtual rootRead append => exact header.rootRead
    | real header nonVirtual successorRead rootRead erase childrenRead append parentRead assign => exact header.rootRead

theorem sourceRebuildTuplePush_childData {before after : OwnedHeap}
    {children stack token : Nat} {node : Int} {pre : Value}
    {data : Int → Option (List Value)} {order : List Int}
    (registry : ChildCellRegistry before (.reference children))
    (view : SnapshotDictionaryLists before.heap children data order)
    (stackOwned : before.owners stack = some (.privateStorage token))
    (run : SourceRebuildTuplePushRun stack node pre before after) :
    SnapshotDictionaryLists after.heap children data order := by
  apply snapshotDictionaryLists_ofRaw (sourceRebuildTuplePush_dictionaryFrame view.typed run) view.absent
  intro key value row
  obtain ⟨cell,values,reference,typed,actual⟩ := view.cells key value row
  have read : readSubscript before.heap (.reference children) (.integer key) = some value := by
    simp only [readSubscript,view.typed]
    exact row
  obtain ⟨found,_,same,owned,_⟩ := registry.cells key value read
  have equal : found = cell := Value.reference.inj (same.symm.trans reference)
  subst found
  have different : cell ≠ stack := storage_roles_separate before.owners cell stack _ _ owned stackOwned (by intro impossible; cases impossible)
  exact ⟨cell,values,reference,sourceRebuildTuplePush_arrayFrame typed different run,actual⟩

theorem sourceRebuildDescend_childParentConsistency {before after : OwnedHeap}
    {tree children intervals reverse graph parents roots stack token : Nat} {parent child root : Int} {pre : Value}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues parentValues rootsValues : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (treeTyped : ∃ entries order, before.heap tree = some (.attributes entries order))
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer root))
    (successorField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (rootsField : readAttribute before.heap (.reference tree) "root_succ" = some (.reference roots))
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (rootsTyped : before.heap roots = some (.array rootsValues))
    (view : SnapshotDictionaryLists before.heap children childData childOrder)
    (rootData : childData root = some rootValues) (sourceData : childData parent = some parentValues)
    (childAbsent : childData child = none) (parentAbsent : parentData child = none)
    (consistent : SnapshotChildParentConsistency childData parentData)
    (unique : SnapshotUniqueChildLists childData)
    (stackOwned : before.owners stack = some (.privateStorage token))
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    ∃ childAfter : Int → Option (List Value), ∃ parentAfter : Int → Option Value,
      SnapshotDictionaryLists after.heap children childAfter (childOrder ++ [child]) ∧
      after.heap parents = some (.dictionary parentAfter (parentOrder ++ [child])) ∧
      SnapshotChildParentConsistency childAfter parentAfter ∧
      SnapshotUniqueChildLists childAfter := by
  have childDifferent : child ≠ root := by intro same; rw [same,rootData] at childAbsent; cases childAbsent
  have parentDifferent : parent ≠ child := by intro same; rw [← same,sourceData] at childAbsent; cases childAbsent
  cases run with
  | @descend nodeAdded parentPushed finalState edgeHeap childCell edgeRoot treeNode treeEdge parentPush childPush =>
    obtain ⟨nodeView,nodeParents,nodeRoots,nodeTree⟩ := sourceTreeAddNode_data storage treeTyped rootRead parentField
      rootsField parentTyped rootsTyped view childAbsent parentAbsent rootData treeNode
    have nodeStorage := sourceTreeAddNode_maintained storage treeNode
    have nodeRootRead : readAttribute nodeAdded.heap (.reference tree) "virtual_root" = some (.integer root) := by
      simpa only [readAttribute,nodeTree] using rootRead
    have rootSame : edgeRoot = root := Value.integer.inj
      (Option.some.inj ((sourceTreeAddEdge_virtualRootRead treeEdge).symm.trans nodeRootRead))
    subst edgeRoot
    have nodeSuccessor : readAttribute nodeAdded.heap (.reference tree) "succ" = some (.reference children) := by
      simpa only [readAttribute,nodeTree] using successorField
    have nodeParent : readAttribute nodeAdded.heap (.reference tree) "pred" = some (.reference parents) := by
      simpa only [readAttribute,nodeTree] using parentField
    have nodeRootField : readAttribute nodeAdded.heap (.reference tree) "root_succ" = some (.reference roots) := by
      simpa only [readAttribute,nodeTree] using rootsField
    have nodeRootData : snapshotListDataSet (snapshotListDataSet childData child []) root
        (rootValues ++ [.integer child]) root = some (rootValues ++ [.integer child]) := by
      simp only [snapshotListDataSet,ite_true]
    have nodeSourceData : snapshotListDataSet (snapshotListDataSet childData child []) root
        (rootValues ++ [.integer child]) parent =
        some (if parent = root then rootValues ++ [.integer child] else parentValues) := by
      by_cases same : parent = root
      · simp only [snapshotListDataSet,same,ite_true]
      · simpa only [snapshotListDataSet,same,parentDifferent,ite_false] using sourceData
    have nodeConsistent := snapshotChildParentConsistency_freshNode consistent parentAbsent childAbsent rootData
    have nodeUnique := snapshotUniqueChildLists_freshNode consistent unique parentAbsent childAbsent rootData
    obtain ⟨edgeData,edgeParents,edgeView,edgeParentTyped,edgeConsistent,edgeUnique⟩ :=
      sourceTreeAddEdge_childParentConsistency nodeStorage nodeSuccessor nodeParent nodeRootField nodeParents
        (nodeRoots.trans rootsTyped) nodeView nodeRootData nodeSourceData nodeConsistent nodeUnique treeEdge
    have nodeStack := maintainedHistory_existingOwner storage stackOwned (sourceTreeAddNode_history storage treeNode)
    have edgeStorage := sourceTreeAddEdge_maintained nodeStorage treeEdge
    have firstView := sourceRebuildTuplePush_childData edgeStorage.core.children edgeView nodeStack parentPush
    have firstParent := sourceRebuildTuplePush_dictionaryFrame edgeParentTyped parentPush
    have pushHistory := sourceRebuildTuplePush_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) parentPush
    have pushedStorage := maintainedHistory_projection edgeStorage pushHistory
    have pushedStack := maintainedHistory_existingOwner edgeStorage nodeStack pushHistory
    have finalView := sourceRebuildTuplePush_childData pushedStorage.core.children firstView pushedStack childPush
    have finalParent := sourceRebuildTuplePush_dictionaryFrame firstParent childPush
    exact ⟨edgeData,edgeParents,finalView,finalParent,edgeConsistent,edgeUnique⟩

end LNF.Reducible.DfsD3
