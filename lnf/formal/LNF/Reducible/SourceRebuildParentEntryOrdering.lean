module

import LNF.Reducible.SourceRebuildDescentAcyclic
public import LNF.Reducible.SourceCallerConstructedIntervalValid
import LNF.Reducible.SourceRebuildDescentConsistency
import LNF.Reducible.SourceRebuildPrepareTreeData

public section

/-! Actual descent writes the fresh parent edge; child clock entry is strictly
later than the stored parent entry. Whole temporal-frontier propagation remains open. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem dictionaryWrite_otherKey {heap after : Heap} {dictionary : Nat}
    {key other : Int} {value : Value} (different : other ≠ key)
    (run : dictionaryWrite heap (.reference dictionary) key value = some after) :
    readSubscript after (.reference dictionary) (.integer other) =
      readSubscript heap (.reference dictionary) (.integer other) := by
  cases typed : heap dictionary <;> simp [dictionaryWrite,typed] at run
  rename_i object
  cases object <;> try simp at run
  cases run
  simp [readSubscript,replaceObject,typed,different]


theorem sourceRebuildDescend_parentWrite {before after : OwnedHeap}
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
    ∃ childAfter : Int → Option (List Value), ∃ parentAfter : Int → Option Value,
      SnapshotDictionaryLists after.heap children childAfter (childOrder ++ [child]) ∧
      after.heap parents = some (.dictionary parentAfter (parentOrder ++ [child])) ∧
      readSubscript after.heap (.reference parents) (.integer child) = some (.integer parent) := by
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
    refine ⟨_,_,finalView,finalParent,?_⟩
    simp only [readSubscript,finalParent,combined,ite_true]

theorem sourceRebuildEnterClock_intervalEntry {before after : OwnedHeap}
    {tree children intervals reverse graph visited : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    ∃ cell, readSubscript after.heap (.reference intervals) (.integer node) = some (.reference cell) ∧
      after.heap cell = some (.array [.integer time,.none]) := by
  cases run with
  | enter visit interval reverseWrite =>
    have pointer := ownedArrayStore_pointer interval
    have array := ownedArrayStore_values interval
    have visitedStorage := maintainedHistory_projection storage (rebuildVisitedInsert_history visit)
    have intervalStorage := maintainedStorage_intervalStore visitedStorage interval
    obtain ⟨clock⟩ := intervalStorage.core.clock
    have sameIntervals : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have sameReverse : reverse = clock.reverseAddress := Value.reference.inj clock.reverseReference
    have write := reverseWrite
    rw [sameReverse] at write
    have frame := dictionaryWrite_other_owner_frame clock.reverseOwned clock.intervalOwned (by decide) write
    rw [← sameIntervals] at frame
    exact ⟨_,by simpa only [readSubscript,frame] using pointer,(dictionaryWrite_array_frame array reverseWrite).trans array⟩

theorem sourceRebuildEnterClock_otherIntervalRead {before after : OwnedHeap}
    {tree children intervals reverse graph visited : Nat} {node candidate time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (different : candidate ≠ node)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    readSubscript after.heap (.reference intervals) (.integer candidate) =
      readSubscript before.heap (.reference intervals) (.integer candidate) := by
  cases run with
  | @enter visitedHeap afterHeap intervalled cell visit interval reverseWrite =>
    obtain ⟨clock⟩ := storage.core.clock
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have typed := clock.intervalHeap
    rw [← same] at typed
    have first : visitedHeap intervals = before.heap intervals := by
      rcases rebuildVisitedInsert_primitive visit with equal | mutation
      · rw [equal]
      · cases mutation with
        | change setTyped =>
          exact replaceObject_other _ _ _ _ (by
            intro equal
            have incompatible := setTyped.symm.trans ((congrArg before.heap equal).symm.trans typed)
            cases incompatible)
    have visitedStorage := maintainedHistory_projection storage (rebuildVisitedInsert_history visit)
    have intervalStorage := maintainedStorage_intervalStore visitedStorage interval
    obtain ⟨currentClock⟩ := intervalStorage.core.clock
    have sameIntervals : intervals = currentClock.intervalAddress := Value.reference.inj currentClock.intervalReference
    have sameReverse : reverse = currentClock.reverseAddress := Value.reference.inj currentClock.reverseReference
    have write := reverseWrite
    rw [sameReverse] at write
    have last := dictionaryWrite_other_owner_frame currentClock.reverseOwned currentClock.intervalOwned (by decide) write
    rw [← sameIntervals] at last
    cases interval with
    | store allocate assign =>
      have second := allocateOwned_existingObjects allocate _ _ (first.trans typed)
      have third := dictionaryWrite_otherKey different assign
      simpa only [readSubscript,last,second,first] using third

theorem sourceRebuildDescend_parentPreStrict {before descended entered : OwnedHeap} {popped : Heap} {tuple : Value}
    {tree children intervals reverse graph stack visited : Nat} {parent child time : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (different : parent ≠ child)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (parentPresent : ∃ value, readSubscript before.heap (.reference intervals) (.integer parent) = some value)
    (descend : SourceRebuildDescendRun tree children stack parent child pre before descended)
    (pop : arrayPopLast descended.heap (.reference stack) = some (tuple,popped))
    (enter : SourceRebuildEnterClockRun intervals reverse visited child time ⟨popped,descended.owners⟩ entered) :
    ∃ parentCell childCell parentStart parentPost,
      readSubscript entered.heap (.reference intervals) (.integer parent) = some (.reference parentCell) ∧
      readSubscript entered.heap (.reference intervals) (.integer child) = some (.reference childCell) ∧
      entered.heap parentCell = some (.array [.integer parentStart,sourceIntervalPostValue parentPost]) ∧
      entered.heap childCell = some (.array [.integer time,.none]) ∧ parentStart < time := by
  obtain ⟨value,parentRead⟩ := parentPresent
  obtain ⟨parentCell,parentStart,parentPost,reference,array,bound,postBound⟩ := shape parent value parentRead
  rw [reference] at parentRead
  obtain ⟨clock⟩ := storage.core.clock
  obtain ⟨ownedCell,ownedReference,owned⟩ := clock.cellsOwned parent _ parentRead
  have equal : ownedCell = parentCell := Value.reference.inj ownedReference.symm
  subst ownedCell
  obtain ⟨parentOwner,parentArray⟩ := sourceRebuildDescend_existingIntervalPayloadFrame storage stackOwned owned array childField descend
  have frame := sourceRebuildDescend_intervalDictionaryFrame storage descend
  have descendedRead : readSubscript descended.heap (.reference intervals) (.integer parent) = some (.reference parentCell) :=
    by simpa only [readSubscript,frame] using parentRead
  have descendedStorage := maintainedHistory_projection storage (sourceRebuildDescend_history storage descend)
  have descendedStack := maintainedHistory_existingOwner storage stackOwned (sourceRebuildDescend_history storage descend)
  have separate := storage_roles_separate descended.owners parentCell stack (.intervalList parent)
    privateStackRole parentOwner descendedStack (by simp [privateStackRole])
  have poppedArray := (callerArrayPop_addressFrame separate pop).trans parentArray
  obtain ⟨descClock⟩ := descendedStorage.core.clock
  have sameIntervals : intervals = descClock.intervalAddress := Value.reference.inj descClock.intervalReference
  have dictionaryTyped := descClock.intervalHeap
  rw [← sameIntervals] at dictionaryTyped
  have mutation := rebuildArrayPop_mutation pop
  have poppedFrame := arrayMutation_dictionary _ _ mutation _ _ _ dictionaryTyped
  have poppedRead : readSubscript popped (.reference intervals) (.integer parent) = some (.reference parentCell) :=
    by simpa only [readSubscript,poppedFrame] using descendedRead
  have poppedStorage := maintainedStorage_array descendedStorage mutation
  have enteredRead := (sourceRebuildEnterClock_otherIntervalRead poppedStorage different enter).trans poppedRead
  have enteredArray := sourceRebuildEnterClock_arrayContents poppedArray enter
  obtain ⟨childCell,childRead,childArray⟩ := sourceRebuildEnterClock_intervalEntry poppedStorage enter
  exact ⟨parentCell,childCell,parentStart,parentPost,enteredRead,childRead,enteredArray,childArray,bound⟩

theorem sourceRebuildDescend_parentEdgePreStrict {before descended entered : OwnedHeap} {popped : Heap} {tuple : Value}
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
    (visitedOwned : before.owners visited = some privateVisitedRole)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (parentPresent : ∃ value, readSubscript before.heap (.reference intervals) (.integer parent) = some value)
    (descend : SourceRebuildDescendRun tree children stack parent child pre before descended)
    (pop : arrayPopLast descended.heap (.reference stack) = some (tuple,popped))
    (enter : SourceRebuildEnterClockRun intervals reverse visited child time ⟨popped,descended.owners⟩ entered) :
    ∃ parentCell childCell parentStart parentPost,
      readSubscript entered.heap (.reference parents) (.integer child) = some (.integer parent) ∧
      readSubscript entered.heap (.reference intervals) (.integer parent) = some (.reference parentCell) ∧
      readSubscript entered.heap (.reference intervals) (.integer child) = some (.reference childCell) ∧
      entered.heap parentCell = some (.array [.integer parentStart,sourceIntervalPostValue parentPost]) ∧
      entered.heap childCell = some (.array [.integer time,.none]) ∧ parentStart < time := by
  obtain ⟨childAfter,parentAfter,childView,parentTypedAfter,parentRead⟩ :=
    sourceRebuildDescend_parentWrite storage treeTyped rootRead successorField parentField rootsField
      parentTyped rootsTyped view rootData sourceData childAbsent parentAbsent stackOwned descend
  have different : parent ≠ child := by
    intro same
    rw [← same,sourceData] at childAbsent
    cases childAbsent
  obtain ⟨parentCell,childCell,parentStart,parentPost,parentInterval,childInterval,parentArray,childArray,strict⟩ :=
    sourceRebuildDescend_parentPreStrict storage stackOwned successorField different shape parentPresent descend pop enter
  have history := sourceRebuildDescend_history storage descend
  have descendedStorage := maintainedHistory_projection storage history
  have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentField
  have descendedParentOwned := maintainedHistory_existingOwner storage parentOwned history
  have descendedVisitedOwned := maintainedHistory_existingOwner storage visitedOwned history
  have mutation := rebuildArrayPop_mutation pop
  have parentFrame := arrayMutation_dictionary _ _ mutation _ _ _ parentTypedAfter
  have poppedRead : readSubscript popped (.reference parents) (.integer child) = some (.integer parent) := by
    simpa only [readSubscript,parentFrame] using parentRead
  have poppedStorage := maintainedStorage_array descendedStorage mutation
  have frame := sourceRebuildEnterClock_ownedTreeFrame poppedStorage descendedVisitedOwned enter
  have enteredParentFrame := (frame parents .parentDictionary descendedParentOwned rfl).1
  refine ⟨parentCell,childCell,parentStart,parentPost,?_,parentInterval,childInterval,parentArray,childArray,strict⟩
  simpa only [readSubscript,enteredParentFrame] using poppedRead

end LNF.Reducible.DfsD3
