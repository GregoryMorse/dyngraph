module

public import LNF.Reducible.SourceRebuildDescendParentPostProgress
import LNF.Reducible.SourceRebuildSemanticNext

public section

set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildScan_parentPostProgress {before after : OwnedHeap}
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
    (activeParent : readSubscript before.heap (.reference parents) (.integer node) =
      some (sourceRebuildPendingParentFrom .none pendingRows))
    (initialized : SourceRebuildInitializedKeyRows pendingRows previous)
    (openRows : SourceRebuildPendingOpenRows before.heap intervals pendingRows)
    (activeAbsent : node ∉ pendingRows.map (fun row => row.2.1))
    (intervalVisited : SourceRebuildIntervalVisitedKeys before.heap intervals visited)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (progress : SourceRebuildParentPostProgress before.heap parents intervals)
    (cursorOwned : before.owners cursor = some (.privateStorage 11))
    (cursorTyped : before.heap cursor = some (.array [receiver,.integer cursorIndex]))
    (visitedTyped : before.heap visited = some (.set previous))
    (rootVisited : .integer root ∈ previous) (nodeVisited : .integer node ∈ previous)
    (keys : SourceRebuildConstructedKeys childData root previous none)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited none node time
      (.reference cursor) localIndex before finalTime after) :
    SourceRebuildParentPostProgress after.heap parents intervals := by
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
    have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) rows.parentField
    have parentFrame := (treeFrame parents .parentDictionary parentOwned rfl).1
    dsimp only at parentFrame
    have currentActive : readSubscript nextHeap (.reference parents) (.integer node) =
        some (sourceRebuildPendingParentFrom .none pendingRows) := by
      simpa only [readSubscript,parentFrame] using activeParent
    have currentOpen : SourceRebuildPendingOpenRows nextHeap intervals pendingRows := by
      intro row member ready
      exact (sourceRebuildNext_unfinishedPost_iff storage owned next).mpr (openRows row member ready)
    exact ih current currentRows currentPending currentActive currentOpen
      (sourceRebuildNext_intervalVisitedKeys storage visitedTyped intervalVisited next)
      (sourceRebuildNext_intervalPayloadBelow storage owned shape next)
      (sourceRebuildNext_parentPostProgress storage rows.parentField owned progress next)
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
    have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) rows.parentField
    have parentFrame := (treeFrame parents .parentDictionary parentOwned rfl).1
    dsimp only at parentFrame
    have currentActive : readSubscript nextHeap (.reference parents) (.integer node) =
        some (sourceRebuildPendingParentFrom .none pendingRows) := by
      simpa only [readSubscript,parentFrame] using activeParent
    exact sourceRebuildGuardedDescend_parentPostProgress current currentRows sameKeys currentPending.owned
      ((setFrame _ _ visitedTyped).trans visitedTyped) rootVisited keys
      (sourceRebuildNext_intervalVisitedKeys storage visitedTyped intervalVisited next)
      (sourceRebuildNext_intervalPayloadBelow storage owned shape next)
      (sourceRebuildNext_parentPostProgress storage rows.parentField owned progress next) guard descend
  | @exhausted index before after nextHeap next exit =>
    have owned : none = (none : Option Nat) → ∀ address,
        Value.reference cursor = .reference address → before.owners address = some (.privateStorage 11) := by
      intro _ address equal
      simpa only [← Value.reference.inj equal] using cursorOwned
    obtain ⟨treeFrame,setFrame⟩ := sourceRebuildNext_treeSetFrames owned next
    have current := maintainedHistory_projection storage (sourceRebuildNext_history next)
    have currentRows := sourceRebuildRowContents_ownedTreeFrame storage rows treeFrame
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) rows.parentField
    have parentFrame := (treeFrame parents .parentDictionary parentOwned rfl).1
    dsimp only at parentFrame
    have currentActive : readSubscript nextHeap (.reference parents) (.integer node) =
        some (sourceRebuildPendingParentFrom .none pendingRows) := by
      simpa only [readSubscript,parentFrame] using activeParent
    have currentOpen : SourceRebuildPendingOpenRows nextHeap intervals pendingRows := by
      intro row member ready
      exact (sourceRebuildNext_unfinishedPost_iff storage owned next).mpr (openRows row member ready)
    exact sourceRebuildExitClock_parentPostProgress current currentRows.parentField
      (sourceRebuildNext_intervalPayloadBelow storage owned shape next)
      (sourceRebuildNext_parentPostProgress storage rows.parentField owned progress next)
      (fun parent read => sourceRebuildPendingParentChain_activeParentOpen currentActive read initialized currentOpen activeAbsent) exit

end LNF.Reducible.DfsD3
