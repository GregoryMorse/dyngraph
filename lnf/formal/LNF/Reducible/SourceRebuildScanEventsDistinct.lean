module

public import LNF.Reducible.SourceRebuildEventsDistinct

public section

/-! Induction on the actual native scan: visited skips preserve existing
entry/post disjointness, a guarded fresh descent preserves it, and exhaustion exits. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildScan_eventsDistinct {before after : OwnedHeap}
    {tree children intervals reverse graph parents roots stack visited cursor index : Nat}
    {root node time finalTime : Int} {previous : List Value}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues nodeValues rootsValues : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (rows : SourceRebuildRowContents before tree children parents roots root node childData parentData
      childOrder parentOrder rootValues nodeValues rootsValues)
    (stackOwned : before.owners stack = some privateStackRole)
    (cursorOwned : before.owners cursor = some (.privateStorage 11))
    (visitedTyped : before.heap visited = some (.set previous))
    (sameKeys : SnapshotSameChildParentKeys childData parentData)
    (rootVisited : .integer root ∈ previous)
    (keys : SourceRebuildConstructedKeys childData root previous none)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (ordering : SourceIntervalEventsDistinct before.heap intervals)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited none
      node time (.reference cursor) index before finalTime after) :
    SourceIntervalEventsDistinct after.heap intervals := by
  induction run with
  | @skip index before after nextHeap child finalTime next guard tail ih =>
    have owned : none = (none : Option Nat) → ∀ address,
        Value.reference cursor = .reference address → before.owners address = some (.privateStorage 11) := by
      intro _ address equal
      have same : cursor = address := Value.reference.inj equal
      simpa [← same] using cursorOwned
    obtain ⟨treeFrame,setFrame⟩ := sourceRebuildNext_treeSetFrames owned next
    have current := maintainedHistory_projection storage (sourceRebuildNext_history next)
    have currentRows := sourceRebuildRowContents_ownedTreeFrame storage rows treeFrame
    have currentVisited := (setFrame _ _ visitedTyped).trans visitedTyped
    have currentShape := sourceRebuildNext_intervalPayloadBelow storage owned shape next
    have currentOrdering := sourceIntervalEventsDistinct_ofFrames ordering
      (fun _ _ => sourceRebuildNext_entryAt_iff storage owned next)
      (fun _ _ => sourceRebuildNext_postAt_iff storage owned next)
    exact ih current currentRows stackOwned cursorOwned currentVisited currentShape currentOrdering
  | @child index before after nextHeap child next guard descend =>
    have owned : none = (none : Option Nat) → ∀ address,
        Value.reference cursor = .reference address → before.owners address = some (.privateStorage 11) := by
      intro _ address equal
      have same : cursor = address := Value.reference.inj equal
      simpa [← same] using cursorOwned
    obtain ⟨treeFrame,setFrame⟩ := sourceRebuildNext_treeSetFrames owned next
    have current := maintainedHistory_projection storage (sourceRebuildNext_history next)
    have currentRows := sourceRebuildRowContents_ownedTreeFrame storage rows treeFrame
    have currentVisited := (setFrame _ _ visitedTyped).trans visitedTyped
    have currentShape := sourceRebuildNext_intervalPayloadBelow storage owned shape next
    have currentOrdering := sourceIntervalEventsDistinct_ofFrames ordering
      (fun _ _ => sourceRebuildNext_entryAt_iff storage owned next)
      (fun _ _ => sourceRebuildNext_postAt_iff storage owned next)
    have absent : .integer child ∉ previous := by
      simpa only [nativeIntSetContains,currentVisited,Option.some.injEq,decide_eq_false_iff_not] using guard
    have different : child ≠ root := by
      intro same
      apply absent
      simpa [same] using rootVisited
    obtain ⟨childAbsent,parentAbsent⟩ := sourceRebuildConstructedKeys_unvisitedAbsent currentVisited keys sameKeys different guard
    exact sourceIntervalEventsDistinct_ofFrames currentOrdering
      (fun _ _ => sourceRebuildDescend_entryAt_iff current stackOwned currentRows.successorField currentShape descend)
      (fun _ _ => sourceRebuildDescend_postAt_iff current stackOwned currentRows.successorField currentShape descend)
  | @exhausted index before after nextHeap next clock =>
    have owned : none = (none : Option Nat) → ∀ address,
        Value.reference cursor = .reference address → before.owners address = some (.privateStorage 11) := by
      intro _ address equal
      have same : cursor = address := Value.reference.inj equal
      simpa [← same] using cursorOwned
    obtain ⟨treeFrame,setFrame⟩ := sourceRebuildNext_treeSetFrames owned next
    have current := maintainedHistory_projection storage (sourceRebuildNext_history next)
    have currentRows := sourceRebuildRowContents_ownedTreeFrame storage rows treeFrame
    have currentVisited := (setFrame _ _ visitedTyped).trans visitedTyped
    have currentShape := sourceRebuildNext_intervalPayloadBelow storage owned shape next
    have currentOrdering := sourceIntervalEventsDistinct_ofFrames ordering
      (fun _ _ => sourceRebuildNext_entryAt_iff storage owned next)
      (fun _ _ => sourceRebuildNext_postAt_iff storage owned next)
    exact sourceRebuildExitClock_eventsDistinct current currentShape currentOrdering clock

end LNF.Reducible.DfsD3
