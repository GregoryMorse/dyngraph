module

public import LNF.Reducible.SourceRebuildScanEventsDistinct
import LNF.Reducible.SourceRebuildWhileConstructedKeys

public section

/-! Actual native pending-stack while preserves entry/post disjointness. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem pop_shape {before : OwnedHeap} {after : Heap} {value : Value}
    {tree children intervals reverse graph stack : Nat} {ceiling : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals ceiling)
    (run : arrayPopLast before.heap (.reference stack) = some (value,after)) : SourceIntervalPayloadBelowShape after intervals ceiling := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  have typed := clock.intervalHeap
  rw [← same] at typed
  have dictionaryFrame := arrayMutation_dictionary _ _ (rebuildArrayPop_mutation run) _ _ _ typed
  intro candidate cell read
  have previous : readSubscript before.heap (.reference intervals) (.integer candidate) = some cell :=
    by simpa only [readSubscript,dictionaryFrame] using read
  obtain ⟨address,start,post,reference,array,startBound,postBound⟩ := shape candidate cell previous
  obtain ⟨ownedAddress,ownedReference,owned⟩ := clock.cellsOwned candidate cell previous
  have equal : ownedAddress = address := Value.reference.inj (ownedReference.symm.trans reference)
  subst ownedAddress
  have different := storage_roles_separate before.owners address stack (.intervalList candidate)
    privateStackRole owned stackOwned (by simp [privateStackRole])
  have frame := callerArrayPop_addressFrame different run
  exact ⟨address,start,post,reference,frame.trans array,startBound,postBound⟩

theorem sourceRebuildWhile_eventsDistinct {before after : OwnedHeap}
    {tree children intervals reverse graph parents roots allsources stack visited : Nat}
    {root time finalTime : Int} {previous : List Value} {pendingRows : List RebuildPendingRow}
    {pendingNode : Option Int} {childData : Int → Option (List Value)}
    {parentData : Int → Option Value} {childOrder parentOrder : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (header : SourceRebuildNativeHeader before tree children parents roots root)
    (view : SnapshotDictionaryLists before.heap children childData childOrder)
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (sameKeys : SnapshotSameChildParentKeys childData parentData)
    (pending : SourceRebuildPendingStack before stack pendingRows)
    (keyRows : SourceRebuildPendingKeyRows pendingRows previous pendingNode)
    (visitedOwned : before.owners visited = some (.privateStorage 3))
    (visitedTyped : before.heap visited = some (.set previous))
    (keys : SourceRebuildConstructedKeys childData root previous pendingNode)
    (rootReady : .integer root ∈ previous ∨ pendingNode = some root)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (ordering : SourceIntervalEventsDistinct before.heap intervals)
    (run : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none
      time before finalTime after) : SourceIntervalEventsDistinct after.heap intervals := by
  induction run generalizing previous pendingRows pendingNode childData parentData childOrder parentOrder with
  | done guard => exact ordering
  | @step before prepared iterated after popped tuple pre nextPre size node time preparedTime nextTime finalTime
      length notEmpty pop nodeRead preRead prepare scan tail ih =>
    obtain ⟨prior,address,split,valueEq,poppedPending,poppedCursor⟩ :=
      sourceRebuildPendingStack_pop pending pop nodeRead preRead
    obtain ⟨pendingEq,initialized,nodeReady⟩ := sourceRebuildPendingKeyRows_pop split keyRows
    have rootPresent : childData root ≠ none := by
      intro absent
      exact ((keys root).mp absent).1 rfl
    have nodePresent : childData node ≠ none := by
      intro absent
      obtain ⟨different,unvisited,notPending⟩ := (keys node).mp absent
      rcases nodeReady with fresh | old
      · exact notPending (by simpa [fresh] using pendingEq)
      · exact unvisited old
    obtain ⟨rootValues,rootData⟩ := Option.ne_none_iff_exists'.mp rootPresent
    obtain ⟨nodeValues,sourceData⟩ := Option.ne_none_iff_exists'.mp nodePresent
    obtain ⟨rootsValues,rootsTyped⟩ := header.rootsTyped
    have rows : SourceRebuildRowContents before tree children parents roots root node childData parentData
        childOrder parentOrder rootValues nodeValues rootsValues :=
      ⟨header.treeTyped,header.rootRead,header.successorField,header.parentField,header.rootsField,
        parentTyped,rootsTyped,view,rootData,sourceData⟩
    obtain ⟨preparedRows,current,preparedPending,preparedKeyRows,currentTyped,nodeVisited,currentView,
        currentParent,currentKeys,subset,cursor,receiver,index,cursorEq,cursorOwned,cursorTyped⟩ :=
      sourceRebuildPendingStack_constructedKeys_pop storage rows pending keyRows visitedOwned visitedTyped keys
        pop nodeRead preRead prepare
    have poppedHistory : MaintainedBackendHistory tree children intervals reverse graph before ⟨popped,before.owners⟩ :=
      .array (rebuildArrayPop_mutation pop) (.done _)
    have poppedStorage := maintainedHistory_projection storage poppedHistory
    have prepareHistory := sourceRebuildPrepare_history poppedStorage prepare
    have preparedStorage := maintainedHistory_projection poppedStorage prepareHistory
    have preparedHeader := sourceRebuildNativeHeader_history
      (sourceRebuildNativeHeader_history header poppedHistory) prepareHistory
    have rootVisited : .integer root ∈ current := by
      rcases rootReady with old | debt
      · exact subset _ old
      · have same : node = root := by
          by_cases fresh : pre = .none
          · have equal : some node = some root := by simpa [fresh] using pendingEq.symm.trans debt
            exact Option.some.inj equal
          · simp [fresh] at pendingEq
            simp [pendingEq] at debt
        simpa [same] using nodeVisited
    obtain ⟨preparedRootValues,preparedRootsTyped⟩ := preparedHeader.rootsTyped
    have scanRows : SourceRebuildRowContents prepared tree children parents roots root node childData parentData
        childOrder parentOrder rootValues nodeValues preparedRootValues :=
      ⟨preparedHeader.treeTyped,preparedHeader.rootRead,preparedHeader.successorField,preparedHeader.parentField,
        preparedHeader.rootsField,currentParent,preparedRootsTyped,currentView,rootData,sourceData⟩
    rw [cursorEq] at scan
    obtain ⟨iteratedRows,iteratedPendingNode,childAfter,parentAfter,childOrderAfter,parentOrderAfter,
        iteratedPending,iteratedKeyRows,iteratedView,iteratedParent,iteratedVisited,iteratedSame,iteratedKeys⟩ :=
      sourceRebuildScan_pendingConstructedKeys preparedStorage scanRows sameKeys preparedPending preparedKeyRows
        cursorOwned cursorTyped currentTyped rootVisited nodeVisited currentKeys scan
    have scanHistory := sourceRebuildScan_history preparedStorage scan
    have preparedVisitedOwned : prepared.owners visited = some (.privateStorage 3) :=
      maintainedHistory_existingOwner poppedStorage visitedOwned prepareHistory
    have poppedShape := pop_shape storage pending.owned shape pop
    have poppedOrdering := sourceIntervalEventsDistinct_ofFrames ordering
      (fun _ _ => sourceRebuildPop_entryAt_iff storage pending.owned pop)
      (fun _ _ => sourceRebuildPop_postAt_iff storage pending.owned pop)
    have preparedOrdering := sourceRebuildPrepare_eventsDistinct poppedStorage poppedShape poppedOrdering prepare
    have preparedShape := sourceRebuildPrepare_intervalPayloadBelow poppedStorage poppedShape prepare
    have scannedOrdering := sourceRebuildScan_eventsDistinct preparedStorage scanRows preparedPending.owned cursorOwned
      currentTyped sameKeys rootVisited currentKeys preparedShape preparedOrdering scan
    have owned : none = (none : Option Nat) → ∀ address,
        Value.reference cursor = .reference address → prepared.owners address = some (.privateStorage 11) := by
      intro _ address equal
      have same : cursor = address := Value.reference.inj equal
      simpa [← same] using cursorOwned
    have scannedShape := sourceRebuildScan_intervalPayloadBelow preparedStorage preparedPending.owned
      scanRows.successorField owned preparedShape scan
    exact ih (maintainedHistory_projection preparedStorage scanHistory)
      (sourceRebuildNativeHeader_history preparedHeader scanHistory) iteratedView iteratedParent iteratedSame
      iteratedPending iteratedKeyRows (maintainedHistory_existingOwner preparedStorage preparedVisitedOwned scanHistory)
      iteratedVisited iteratedKeys (Or.inl rootVisited) scannedShape scannedOrdering

end LNF.Reducible.DfsD3
