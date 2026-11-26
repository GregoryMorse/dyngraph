module

public import LNF.Reducible.SourceTreeParentChildReverse
import LNF.Reducible.SourceRebuildDescentConsistency
import LNF.Reducible.SourceRebuildTraversalGraph
import LNF.Reducible.SourceRebuildTupleContinuation

public section

/-! Actual descent retains parent-to-child incidence through both executed
    node/edge updates and both tuple pushes. No desired output premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildDescend_parentChildReverse {before after : OwnedHeap}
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
    (reverseIncidence : SnapshotParentChildReverse childData parentData)
    (stackOwned : before.owners stack = some (.privateStorage token))
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    ∃ childAfter : Int → Option (List Value), ∃ parentAfter : Int → Option Value,
      SnapshotDictionaryLists after.heap children childAfter (childOrder ++ [child]) ∧
      after.heap parents = some (.dictionary parentAfter (parentOrder ++ [child])) ∧
      SnapshotParentChildReverse childAfter parentAfter := by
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
    have nodeReverse := snapshotParentChildReverse_freshNode reverseIncidence childAbsent rootData
    obtain ⟨edgeData,edgeParents,edgeView,edgeParentTyped,edgeReverse⟩ :=
      sourceTreeAddEdge_parentChildReverse nodeStorage nodeSuccessor nodeParent nodeRootField nodeParents
        (nodeRoots.trans rootsTyped) nodeView nodeRootData nodeSourceData nodeReverse treeEdge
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
    exact ⟨edgeData,edgeParents,finalView,finalParent,edgeReverse⟩

end LNF.Reducible.DfsD3
