module

public import LNF.Reducible.SourceRebuildPendingDistinct
import LNF.Reducible.SourceRebuildPendingLoop
import LNF.Reducible.SourceRebuildSemanticNext

public section

/-! One induction binds actual native scan pushes to the exact pending-key
    frontier. Earlier rows are initialized/visited, not arbitrary AFTER data. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildScan_pendingDistinctConstructedKeys {before after : OwnedHeap}
    {tree children intervals reverse graph parents roots stack visited cursor localIndex : Nat}
    {root node time finalTime cursorIndex : Int} {receiver : Value}
    {previous : List Value} {pendingRows : List RebuildPendingRow}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues nodeValues rootsValues : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (rows : SourceRebuildRowContents before tree children parents roots root node childData parentData
      childOrder parentOrder rootValues nodeValues rootsValues)
    (sameKeys : SnapshotSameChildParentKeys childData parentData)
    (pending : SourceRebuildPendingStack before stack pendingRows)
    (unique : SourceRebuildPendingDistinct pendingRows)
    (activeAbsent : node ∉ pendingRows.map (fun row => row.2.1))
    (initialized : SourceRebuildInitializedKeyRows pendingRows previous)
    (cursorOwned : before.owners cursor = some (.privateStorage 11))
    (cursorTyped : before.heap cursor = some (.array [receiver,.integer cursorIndex]))
    (visitedTyped : before.heap visited = some (.set previous))
    (rootVisited : .integer root ∈ previous) (nodeVisited : .integer node ∈ previous)
    (keys : SourceRebuildConstructedKeys childData root previous none)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited none node time
      (.reference cursor) localIndex before finalTime after) :
    ∃ finalRows : List RebuildPendingRow, ∃ pendingNode : Option Int,
      ∃ childAfter : Int → Option (List Value), ∃ parentAfter : Int → Option Value,
      ∃ childOrderAfter parentOrderAfter : List Int,
      SourceRebuildPendingStack after stack finalRows ∧
      SourceRebuildPendingKeyRows finalRows previous pendingNode ∧
      SnapshotDictionaryLists after.heap children childAfter childOrderAfter ∧
      after.heap parents = some (.dictionary parentAfter parentOrderAfter) ∧
      after.heap visited = some (.set previous) ∧
      SnapshotSameChildParentKeys childAfter parentAfter ∧
      SourceRebuildConstructedKeys childAfter root previous pendingNode ∧
      SourceRebuildPendingDistinct finalRows := by
  induction run generalizing cursorIndex with
  | @skip index before after nextHeap child finalTime next guard tail ih =>
    have owned : none = (none : Option Nat) → ∀ address,
        Value.reference cursor = .reference address → before.owners address = some (.privateStorage 11) := by
      intro _ address equal
      have same : cursor = address := Value.reference.inj equal
      simpa [← same] using cursorOwned
    obtain ⟨treeFrame,setFrame⟩ := sourceRebuildNext_treeSetFrames owned next
    have current := maintainedHistory_projection storage (sourceRebuildNext_history next)
    have currentRows := sourceRebuildRowContents_ownedTreeFrame storage rows treeFrame
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    have currentCursor := sourceRebuildNativeNext_cursorContents cursorTyped next
    exact ih current currentRows currentPending cursorOwned currentCursor
      ((setFrame _ _ visitedTyped).trans visitedTyped)
  | @child index before after nextHeap child next guard descend =>
    have owned : none = (none : Option Nat) → ∀ address,
        Value.reference cursor = .reference address → before.owners address = some (.privateStorage 11) := by
      intro _ address equal
      have same : cursor = address := Value.reference.inj equal
      simpa [← same] using cursorOwned
    obtain ⟨treeFrame,setFrame⟩ := sourceRebuildNext_treeSetFrames owned next
    have current := maintainedHistory_projection storage (sourceRebuildNext_history next)
    have currentRows := sourceRebuildRowContents_ownedTreeFrame storage rows treeFrame
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    have currentCursor := sourceRebuildNativeNext_cursorContents cursorTyped next
    have currentVisited := (setFrame _ _ visitedTyped).trans visitedTyped
    have absent : .integer child ∉ previous := by
      simpa only [nativeIntSetContains,currentVisited,Option.some.injEq,decide_eq_false_iff_not] using guard
    have different : child ≠ root := by intro same; apply absent; simpa [same] using rootVisited
    obtain ⟨childAfter,parentAfter,view,parentTyped,afterVisited,afterSame,frontier⟩ :=
      sourceRebuildDescend_constructedKeys current currentRows.treeTyped currentRows.rootRead currentRows.successorField
        currentRows.parentField currentRows.rootsField currentRows.parentTyped currentRows.rootsTyped currentRows.view
        currentRows.rootData currentRows.sourceData sameKeys currentPending.owned currentVisited keys different guard descend
    obtain ⟨parentTuple,childTuple,afterPending⟩ := sourceRebuildPendingStack_descend current currentPending
      (Or.inr ⟨cursor,receiver,_,rfl,cursorOwned,currentCursor⟩) currentRows.successorField descend
    have afterKeyRows : SourceRebuildPendingKeyRows
        (pendingRows ++ [(parentTuple,node,.reference cursor),(childTuple,child,.none)]) previous (some child) := by
      refine ⟨pendingRows ++ [(parentTuple,node,.reference cursor)],childTuple,by simp [List.append_assoc],?_,absent⟩
      intro row member
      rcases List.mem_append.mp member with old | new
      · exact initialized row old
      · have equal : row = (parentTuple,node,Value.reference cursor) := by simpa using new
        subst row
        exact ⟨by simp,nodeVisited⟩
    exact ⟨_,some child,childAfter,parentAfter,childOrder ++ [child],parentOrder ++ [child],
      afterPending,afterKeyRows,view,parentTyped,afterVisited,afterSame,frontier,
      sourceRebuildPendingDistinct_descend unique activeAbsent initialized nodeVisited absent⟩
  | @exhausted index before after nextHeap next clock =>
    have owned : none = (none : Option Nat) → ∀ address,
        Value.reference cursor = .reference address → before.owners address = some (.privateStorage 11) := by
      intro _ address equal
      have same : cursor = address := Value.reference.inj equal
      simpa [← same] using cursorOwned
    obtain ⟨treeFrame,setFrame⟩ := sourceRebuildNext_treeSetFrames owned next
    have current := maintainedHistory_projection storage (sourceRebuildNext_history next)
    have currentRows := sourceRebuildRowContents_ownedTreeFrame storage rows treeFrame
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    obtain ⟨clockFrame,clockSetFrame⟩ := sourceRebuildExitClock_treeSetFrames current clock
    have finalRows := sourceRebuildRowContents_ownedTreeFrame current currentRows clockFrame
    have currentVisited := (setFrame _ _ visitedTyped).trans visitedTyped
    exact ⟨pendingRows,none,childData,parentData,childOrder,parentOrder,
      sourceRebuildPendingStack_exitClock current currentPending clock,initialized,finalRows.view,finalRows.parentTyped,
      (clockSetFrame _ _ currentVisited).trans currentVisited,sameKeys,keys,unique⟩

end LNF.Reducible.DfsD3
