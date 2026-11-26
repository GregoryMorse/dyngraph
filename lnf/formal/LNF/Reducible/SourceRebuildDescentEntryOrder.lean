module

public import LNF.Reducible.SourceRebuildIntervalVisitedKeys
public import LNF.Reducible.SourceRebuildClockEntryBounds
import LNF.Reducible.SourceRebuildDescentConsistency
public import LNF.Reducible.SourceRebuildParentEntryFrames

public section

/-! Actual fresh-child parent overwrite preserves entry ordering. The source
visited guard supplies interval absence via the executed converse key invariant. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildDescend_parentDictionary {before after : OwnedHeap}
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
    (stackOwned : before.owners stack = some (.privateStorage token))
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    after.heap parents = some (.dictionary
      (fun current => if current = child then some (.integer parent) else parentData current)
      (parentOrder ++ [child])) := by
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
    obtain ⟨_,edgeView,edgeParentTyped⟩ := sourceTreeAddEdge_data nodeStorage nodeSuccessor nodeParent
      nodeRootField nodeParents (nodeRoots.trans rootsTyped) nodeView nodeRootData nodeSourceData treeEdge
    have combined : snapshotAddEdgeParents
        (fun current => if current = child then some (.integer root) else parentData current) root parent child =
        (fun current => if current = child then some (.integer parent) else parentData current) := by
      funext current
      by_cases virtual : parent = root
      · simp only [snapshotAddEdgeParents,virtual,ite_true]
      · by_cases atChild : current = child <;> simp only [snapshotAddEdgeParents,virtual,atChild,ite_false,ite_true]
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
    simpa only [combined] using finalParent

theorem sourceRebuildDescend_entryAt_iff {before after : OwnedHeap}
    {tree children intervals reverse graph stack : Nat} {parent child candidate start time : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    SourceIntervalEntryAt after.heap intervals candidate start ↔ SourceIntervalEntryAt before.heap intervals candidate start := by
  have frame := sourceRebuildDescend_intervalDictionaryFrame storage run
  obtain ⟨clock⟩ := storage.core.clock
  have forward : ∀ cell oldStart post,
      readSubscript before.heap (.reference intervals) (.integer candidate) = some (.reference cell) →
      before.heap cell = some (.array [.integer oldStart,post]) →
      after.heap cell = some (.array [.integer oldStart,post]) := by
    intro cell oldStart post read typed
    obtain ⟨ownedCell,reference,owned⟩ := clock.cellsOwned candidate _ read
    have equal : cell = ownedCell := Value.reference.inj reference
    subst ownedCell
    exact (sourceRebuildDescend_existingIntervalPayloadFrame storage stackOwned owned typed childField run).2
  constructor
  · rintro ⟨cell,post,read,array⟩
    have previous : readSubscript before.heap (.reference intervals) (.integer candidate) = some (.reference cell) :=
      by simpa only [readSubscript,frame] using read
    obtain ⟨oldCell,oldStart,oldPost,reference,oldArray,bound,postBound⟩ := shape candidate _ previous
    have equal : cell = oldCell := Value.reference.inj reference
    subst oldCell
    have current := forward cell oldStart _ previous oldArray
    have starts : oldStart = start := by
      have equal := Option.some.inj (current.symm.trans array)
      exact Value.integer.inj (List.cons.inj (Object.array.inj equal)).1
    subst oldStart
    exact ⟨cell,sourceIntervalPostValue oldPost,previous,oldArray⟩
  · rintro ⟨cell,post,read,array⟩
    exact ⟨cell,post,by simpa only [readSubscript,frame] using read,forward cell start post read array⟩

theorem sourceRebuildDescend_parentEntryOrder {before after : OwnedHeap}
    {tree children intervals reverse graph parents roots stack : Nat} {parent child root time : Int} {pre : Value}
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
    (stackOwned : before.owners stack = some privateStackRole)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (ordering : SourceParentEntryOrder before.heap parents intervals)
    (intervalAbsent : readSubscript before.heap (.reference intervals) (.integer child) = none)
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) : SourceParentEntryOrder after.heap parents intervals := by
  have dictionary := sourceRebuildDescend_parentDictionary storage treeTyped rootRead successorField parentField rootsField
    parentTyped rootsTyped view rootData sourceData childAbsent parentAbsent stackOwned run
  intro candidate ancestor childStart parentStart read childEntry parentEntry
  have previousChild := (sourceRebuildDescend_entryAt_iff storage stackOwned successorField shape run).mp childEntry
  have previousParent := (sourceRebuildDescend_entryAt_iff storage stackOwned successorField shape run).mp parentEntry
  by_cases same : candidate = child
  · subst candidate
    obtain ⟨cell,post,read,array⟩ := previousChild
    rw [intervalAbsent] at read
    cases read
  · have previous : readSubscript before.heap (.reference parents) (.integer candidate) = some (.integer ancestor) := by
      simpa only [readSubscript,dictionary,parentTyped,same,ite_false] using read
    exact ordering candidate ancestor childStart parentStart previous previousChild previousParent

theorem sourceRebuildGuardedDescend_parentEntryOrder {before after : OwnedHeap}
    {tree children intervals reverse graph parents roots stack visited : Nat} {parent child root time : Int} {pre : Value}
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
    (stackOwned : before.owners stack = some privateStackRole)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (ordering : SourceParentEntryOrder before.heap parents intervals)
    (keys : SourceRebuildIntervalVisitedKeys before.heap intervals visited)
    (guard : nativeIntSetContains before.heap (.reference visited) child = some false)
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) : SourceParentEntryOrder after.heap parents intervals := by
  exact sourceRebuildDescend_parentEntryOrder storage treeTyped rootRead successorField parentField rootsField
    parentTyped rootsTyped view rootData sourceData childAbsent parentAbsent stackOwned shape ordering
    (sourceRebuildFreshGuard_intervalAbsent keys guard) run

end LNF.Reducible.DfsD3
