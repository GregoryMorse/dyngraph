module

public import LNF.Reducible.SourceRebuildDescentEntryOrder
public import LNF.Reducible.SourceRebuildConstructedKeys
public import LNF.Reducible.SourceRebuildScanConstructedKeys

public section

/-! Induction on the actual native scan: visited skips preserve existing
entry ordering, a guarded fresh descent preserves it, and exhaustion exits. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildScan_parentEntryOrder {before after : OwnedHeap}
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
    (intervalKeys : SourceRebuildIntervalVisitedKeys before.heap intervals visited)
    (ordering : SourceParentEntryOrder before.heap parents intervals)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited none
      node time (.reference cursor) index before finalTime after) :
    SourceParentEntryOrder after.heap parents intervals := by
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
    have currentKeys := sourceRebuildNext_intervalVisitedKeys storage visitedTyped intervalKeys next
    have currentOrdering := sourceRebuildNext_parentEntryOrder storage rows.parentField owned ordering next
    exact ih current currentRows stackOwned cursorOwned currentVisited currentShape currentKeys currentOrdering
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
    have currentKeys := sourceRebuildNext_intervalVisitedKeys storage visitedTyped intervalKeys next
    have currentOrdering := sourceRebuildNext_parentEntryOrder storage rows.parentField owned ordering next
    have absent : .integer child ∉ previous := by
      simpa only [nativeIntSetContains,currentVisited,Option.some.injEq,decide_eq_false_iff_not] using guard
    have different : child ≠ root := by
      intro same
      apply absent
      simpa [same] using rootVisited
    obtain ⟨childAbsent,parentAbsent⟩ := sourceRebuildConstructedKeys_unvisitedAbsent currentVisited keys sameKeys different guard
    exact sourceRebuildGuardedDescend_parentEntryOrder current currentRows.treeTyped currentRows.rootRead
      currentRows.successorField currentRows.parentField currentRows.rootsField currentRows.parentTyped
      currentRows.rootsTyped currentRows.view currentRows.rootData currentRows.sourceData childAbsent parentAbsent
      stackOwned currentShape currentOrdering currentKeys guard descend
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
    have currentKeys := sourceRebuildNext_intervalVisitedKeys storage visitedTyped intervalKeys next
    have currentOrdering := sourceRebuildNext_parentEntryOrder storage rows.parentField owned ordering next
    exact sourceRebuildExitClock_parentEntryOrder current currentRows.parentField currentShape currentOrdering clock

end LNF.Reducible.DfsD3
