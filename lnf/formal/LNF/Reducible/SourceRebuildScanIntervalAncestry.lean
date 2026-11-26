module

public import LNF.Reducible.SourceRebuildPrepareDescendIntervalAncestry
import LNF.Reducible.SourceRebuildSemanticNext

public section

set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildScan_intervalAncestry {before after : OwnedHeap}
    {tree children intervals reverse graph parents roots stack visited cursor localIndex : Nat}
    {root node time finalTime cursorIndex : Int} {receiver : Value} {previous : List Value}
    {pendingRows : List RebuildPendingRow} {childData : Int → Option (List Value)}
    {parentData : Int → Option Value} {childOrder parentOrder : List Int}
    {rootValues nodeValues rootsValues : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (rows : SourceRebuildRowContents before tree children parents roots root node childData parentData
      childOrder parentOrder rootValues nodeValues rootsValues)
    (sameKeys : SnapshotSameChildParentKeys childData parentData)
    (pending : SourceRebuildPendingStack before stack pendingRows)
    (activeOpen : SourceRebuildUnfinishedPost before.heap intervals node)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (ancestry : SourceIntervalAncestry before.heap parents intervals)
    (cursorOwned : before.owners cursor = some (.privateStorage 11))
    (cursorTyped : before.heap cursor = some (.array [receiver,.integer cursorIndex]))
    (visitedTyped : before.heap visited = some (.set previous))
    (rootVisited : .integer root ∈ previous) (nodeVisited : .integer node ∈ previous)
    (keys : SourceRebuildConstructedKeys childData root previous none)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited none node time
      (.reference cursor) localIndex before finalTime after) :
    SourceIntervalAncestry after.heap parents intervals := by
  induction run generalizing cursorIndex with
  | @skip index before after nextHeap child finalTime next guard tail ih =>
    have owned : none = (none : Option Nat) → ∀ address,
        Value.reference cursor = .reference address → before.owners address = some (.privateStorage 11) := by
      intro _ address equal
      simpa only [← Value.reference.inj equal] using cursorOwned
    obtain ⟨treeFrame,setFrame⟩ := sourceRebuildNext_treeSetFrames owned next
    have current := maintainedHistory_projection storage (sourceRebuildNext_history next)
    have currentRows := sourceRebuildRowContents_ownedTreeFrame storage rows treeFrame
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    have currentCursor := sourceRebuildNativeNext_cursorContents cursorTyped next
    exact ih current currentRows currentPending
      ((sourceRebuildNext_unfinishedPost_iff storage owned next).mpr activeOpen)
      (sourceRebuildNext_intervalPayloadBelow storage owned shape next)
      (sourceRebuildNext_intervalAncestry storage rows.parentField owned ancestry next)
      cursorOwned currentCursor ((setFrame _ _ visitedTyped).trans visitedTyped)
  | @child index before after nextHeap child next guard descend =>
    have owned : none = (none : Option Nat) → ∀ address,
        Value.reference cursor = .reference address → before.owners address = some (.privateStorage 11) := by
      intro _ address equal
      simpa only [← Value.reference.inj equal] using cursorOwned
    obtain ⟨treeFrame,setFrame⟩ := sourceRebuildNext_treeSetFrames owned next
    have current := maintainedHistory_projection storage (sourceRebuildNext_history next)
    have currentRows := sourceRebuildRowContents_ownedTreeFrame storage rows treeFrame
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    have currentCursor := sourceRebuildNativeNext_cursorContents cursorTyped next
    exact sourceRebuildGuardedDescend_intervalAncestry current currentRows sameKeys currentPending.owned
      ((setFrame _ _ visitedTyped).trans visitedTyped) rootVisited keys
      (sourceRebuildNext_intervalPayloadBelow storage owned shape next)
      (sourceRebuildNext_intervalAncestry storage rows.parentField owned ancestry next) guard descend
  | @exhausted index before after nextHeap next exit =>
    have owned : none = (none : Option Nat) → ∀ address,
        Value.reference cursor = .reference address → before.owners address = some (.privateStorage 11) := by
      intro _ address equal
      simpa only [← Value.reference.inj equal] using cursorOwned
    obtain ⟨treeFrame,setFrame⟩ := sourceRebuildNext_treeSetFrames owned next
    have current := maintainedHistory_projection storage (sourceRebuildNext_history next)
    have currentRows := sourceRebuildRowContents_ownedTreeFrame storage rows treeFrame
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    exact sourceRebuildExitClock_intervalAncestry current currentRows.parentField
      (sourceRebuildNext_intervalPayloadBelow storage owned shape next)
      ((sourceRebuildNext_unfinishedPost_iff storage owned next).mpr activeOpen)
      (sourceRebuildNext_intervalAncestry storage rows.parentField owned ancestry next) exit

end LNF.Reducible.DfsD3
