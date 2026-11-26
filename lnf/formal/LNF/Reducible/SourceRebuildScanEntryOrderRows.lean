module

public import LNF.Reducible.SourceRebuildPendingEntryOrder
import LNF.Reducible.SourceRebuildSemanticNext

public section

/-! Native scan preserves initialized pending entry order, including the exact
    parent re-push followed by an unentered None child tuple. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildPendingEntryOrder_pushFresh {heap : Heap} {intervals parentTuple childTuple cursor : Nat}
    {rows : List RebuildPendingRow} {node child : Int}
    (ordered : SourceRebuildPendingEntryOrder heap intervals rows)
    (activeAfter : SourceRebuildActiveEntryAfter heap intervals rows node) :
    SourceRebuildPendingEntryOrder heap intervals
      (rows ++ [(parentTuple,node,.reference cursor),(childTuple,child,.none)]) := by
  have parentOrder : SourceRebuildPendingEntryOrder heap intervals (rows ++ [(parentTuple,node,.reference cursor)]) := by
    apply List.pairwise_append.mpr
    refine ⟨ordered,by simp,?_⟩
    intro first member second singleton firstReady secondReady a b firstEntry secondEntry
    have equal : second = (parentTuple,node,Value.reference cursor) := by simpa using singleton
    subst second
    exact activeAfter first member firstReady a b firstEntry secondEntry
  have childOrder : SourceRebuildPendingEntryOrder heap intervals
      ((rows ++ [(parentTuple,node,.reference cursor)]) ++ [(childTuple,child,.none)]) := by
    apply List.pairwise_append.mpr
    refine ⟨parentOrder,by simp,?_⟩
    intro first member second singleton firstReady secondReady a b firstEntry secondEntry
    have equal : second = (childTuple,child,Value.none) := by simpa using singleton
    subst second
    exact False.elim (secondReady rfl)
  simpa only [List.append_assoc,List.singleton_append] using childOrder

theorem sourceRebuildScan_pendingEntryOrder {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited cursor localIndex : Nat}
    {node time finalTime cursorIndex : Int} {receiver : Value} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (pending : SourceRebuildPendingStack before stack rows)
    (cursorOwned : before.owners cursor = some (.privateStorage 11))
    (cursorTyped : before.heap cursor = some (.array [receiver,.integer cursorIndex]))
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (ordered : SourceRebuildPendingEntryOrder before.heap intervals rows)
    (activeAfter : SourceRebuildActiveEntryAfter before.heap intervals rows node)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited none node time
      (.reference cursor) localIndex before finalTime after) :
    ∃ finalRows, SourceRebuildPendingStack after stack finalRows ∧
      SourceRebuildPendingEntryOrder after.heap intervals finalRows := by
  induction run generalizing cursorIndex with
  | @skip index before after nextHeap child finalTime next guard tail ih =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    have currentCursor := sourceRebuildNativeNext_cursorContents cursorTyped next
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at frame
    have owned : none = (none : Option Nat) → ∀ address,
        Value.reference cursor = .reference address → before.owners address = some (.privateStorage 11) := by
      intro _ address equal
      simpa only [← Value.reference.inj equal] using cursorOwned
    have frames := fun candidate start => (sourceRebuildNext_entryAt_iff (candidate := candidate) (start := start) storage owned next).mp
    exact ih current currentPending cursorOwned currentCursor
      (by simpa only [readAttribute,frame] using childField)
      (sourceRebuildNext_intervalPayloadBelow storage owned shape next)
      (sourceRebuildPendingEntryOrder_ofFrames ordered (fun row _ start => frames row.2.1 start))
      (sourceRebuildActiveEntryAfter_ofFrames activeAfter (fun row _ start => frames row.2.1 start) (frames node))
  | @child index before after nextHeap child next guard descend =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    have currentCursor := sourceRebuildNativeNext_cursorContents cursorTyped next
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at frame
    have currentField : readAttribute nextHeap (.reference tree) "succ" = some (.reference children) :=
      by simpa only [readAttribute,frame] using childField
    have owned : none = (none : Option Nat) → ∀ address,
        Value.reference cursor = .reference address → before.owners address = some (.privateStorage 11) := by
      intro _ address equal
      simpa only [← Value.reference.inj equal] using cursorOwned
    obtain ⟨parentTuple,childTuple,finalPending⟩ := sourceRebuildPendingStack_descend current currentPending
      (Or.inr ⟨cursor,receiver,_,rfl,cursorOwned,currentCursor⟩) currentField descend
    have currentShape := sourceRebuildNext_intervalPayloadBelow storage owned shape next
    have frames := fun candidate start => (sourceRebuildNext_entryAt_iff (candidate := candidate) (start := start) storage owned next).mp
    have currentOrder := sourceRebuildPendingEntryOrder_ofFrames ordered (fun row _ start => frames row.2.1 start)
    have currentActive := sourceRebuildActiveEntryAfter_ofFrames activeAfter (fun row _ start => frames row.2.1 start) (frames node)
    have descendFrames := fun candidate start => (sourceRebuildDescend_entryAt_iff (candidate := candidate) (start := start)
      current currentPending.owned currentField currentShape descend).mp
    have afterOrder := sourceRebuildPendingEntryOrder_ofFrames currentOrder (fun row _ start => descendFrames row.2.1 start)
    have afterActive := sourceRebuildActiveEntryAfter_ofFrames currentActive (fun row _ start => descendFrames row.2.1 start) (descendFrames node)
    exact ⟨_,finalPending,sourceRebuildPendingEntryOrder_pushFresh afterOrder afterActive⟩
  | @exhausted index before after nextHeap next exit =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    have owned : none = (none : Option Nat) → ∀ address,
        Value.reference cursor = .reference address → before.owners address = some (.privateStorage 11) := by
      intro _ address equal
      simpa only [← Value.reference.inj equal] using cursorOwned
    have currentShape := sourceRebuildNext_intervalPayloadBelow storage owned shape next
    have frames := fun candidate start => (sourceRebuildNext_entryAt_iff (candidate := candidate) (start := start) storage owned next).mp
    have currentOrder := sourceRebuildPendingEntryOrder_ofFrames ordered (fun row _ start => frames row.2.1 start)
    exact ⟨rows,sourceRebuildPendingStack_exitClock current currentPending exit,
      sourceRebuildPendingEntryOrder_ofFrames currentOrder
        (fun row _ start => (sourceRebuildExitClock_entryAt_iff (candidate := row.2.1) (start := start) current currentShape exit).mp)⟩

end LNF.Reducible.DfsD3
