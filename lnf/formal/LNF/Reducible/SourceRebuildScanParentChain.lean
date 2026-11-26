module

public import LNF.Reducible.SourceRebuildDescendParentChain
import LNF.Reducible.SourceRebuildSemanticNext

public section

/-! Actual native scan transports suspended parent chains through next/exit
frames and constructs child chains from the guarded dictionary write. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildScan_pendingParentChain {before after : OwnedHeap}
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
    (chain : SourceRebuildPendingParentChain before.heap parents pendingRows)
    (activeParent : readSubscript before.heap (.reference parents) (.integer node) =
      some (sourceRebuildPendingParentFrom .none pendingRows))
    (initialized : SourceRebuildInitializedKeyRows pendingRows previous)
    (cursorOwned : before.owners cursor = some (.privateStorage 11))
    (cursorTyped : before.heap cursor = some (.array [receiver,.integer cursorIndex]))
    (visitedTyped : before.heap visited = some (.set previous))
    (rootVisited : .integer root ∈ previous) (nodeVisited : .integer node ∈ previous)
    (keys : SourceRebuildConstructedKeys childData root previous none)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited none node time
      (.reference cursor) localIndex before finalTime after) :
    ∃ finalRows, SourceRebuildPendingStack after stack finalRows ∧
      SourceRebuildPendingParentChain after.heap parents finalRows := by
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
    have currentChain : SourceRebuildPendingParentChain nextHeap parents pendingRows :=
      sourceRebuildPendingParentChainFrom_frame chain parentFrame
    have currentActive : readSubscript nextHeap (.reference parents) (.integer node) =
        some (sourceRebuildPendingParentFrom .none pendingRows) := by
      simpa only [readSubscript,parentFrame] using activeParent
    exact ih current currentRows currentPending currentChain currentActive cursorOwned currentCursor
      ((setFrame _ _ visitedTyped).trans visitedTyped)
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
    have currentChain : SourceRebuildPendingParentChain nextHeap parents pendingRows :=
      sourceRebuildPendingParentChainFrom_frame chain parentFrame
    have currentActive : readSubscript nextHeap (.reference parents) (.integer node) =
        some (sourceRebuildPendingParentFrom .none pendingRows) := by
      simpa only [readSubscript,parentFrame] using activeParent
    obtain ⟨parentTuple,childTuple,finalPending,finalChain,childParent⟩ :=
      sourceRebuildGuardedDescend_pendingParentChain current currentRows sameKeys currentPending currentChain
        currentActive initialized cursorOwned currentCursor ((setFrame _ _ visitedTyped).trans visitedTyped)
        rootVisited nodeVisited keys guard descend
    exact ⟨_,finalPending,finalChain⟩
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
    obtain ⟨exitFrame,exitSetFrame⟩ := sourceRebuildExitClock_treeSetFrames current exit
    have currentParentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) current.core.fields (by decide) currentRows.parentField
    have finalParentFrame := (exitFrame parents .parentDictionary currentParentOwned rfl).1
    exact ⟨pendingRows,sourceRebuildPendingStack_exitClock current currentPending exit,
      sourceRebuildPendingParentChainFrom_frame chain (finalParentFrame.trans parentFrame)⟩

end LNF.Reducible.DfsD3
