module

public import LNF.Reducible.SourceRebuildEnterOrderedBrackets
import LNF.Reducible.SourceRebuildSemanticNext

public section

/-! Native cursor/stack writes preserve bracket observations. Scan derives
its actual exit prerequisites from the BEFORE initialized frontier/coverage. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildNext_orderedBrackets {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph index : Nat} {pre : Value} {result : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : none = (none : Option Nat) → ∀ address, pre = .reference address → before.owners address = some (.privateStorage 11))
    (brackets : SourceRebuildOrderedBrackets before.heap intervals)
    (run : SourceRebuildNextRun none pre index before.heap result after) :
    SourceRebuildOrderedBrackets after intervals := by
  exact sourceRebuildOrderedBrackets_ofFrames brackets
    (fun _ _ => (sourceRebuildNext_entryAt_iff storage owned run).mp)
    (fun _ _ => (sourceRebuildNext_postAt_iff storage owned run).mp)
    (fun _ => (sourceRebuildNext_unfinishedPost_iff storage owned run).mp)

theorem sourceRebuildDescend_orderedBrackets {before after : OwnedHeap}
    {tree children intervals reverse graph stack : Nat} {parent child time : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (brackets : SourceRebuildOrderedBrackets before.heap intervals)
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    SourceRebuildOrderedBrackets after.heap intervals := by
  have rawShape : SourceIntervalPayloadShape before.heap intervals := by
    intro candidate value read
    obtain ⟨cell,start,post,reference,array,_,_⟩ := shape candidate value read
    exact ⟨cell,start,post,reference,array⟩
  exact sourceRebuildOrderedBrackets_ofFrames brackets
    (fun _ _ => (sourceRebuildDescend_entryAt_iff storage stackOwned childField shape run).mp)
    (fun _ _ => (sourceRebuildDescend_postAt_iff storage stackOwned childField shape run).mp)
    (fun _ => sourceRebuildDescend_unfinishedPost storage stackOwned childField rawShape run)

theorem sourceRebuildPop_orderedBrackets {before : OwnedHeap} {after : Heap} {value : Value}
    {tree children intervals reverse graph stack : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (brackets : SourceRebuildOrderedBrackets before.heap intervals)
    (run : arrayPopLast before.heap (.reference stack) = some (value,after)) :
    SourceRebuildOrderedBrackets after intervals := by
  exact sourceRebuildOrderedBrackets_ofFrames brackets
    (fun _ _ => (sourceRebuildPop_entryAt_iff storage stackOwned run).mp)
    (fun _ _ => (sourceRebuildPop_postAt_iff storage stackOwned run).mp)
    (fun _ => (sourceRebuildPop_unfinishedPost_iff storage stackOwned run).mp)

theorem sourceBackendSeed_orderedBrackets {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool} {intervals reverse : Nat}
    (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    SourceRebuildOrderedBrackets after.heap intervals := by
  have noEntry : ∀ candidate stamp, ¬ SourceIntervalEntryAt after.heap intervals candidate stamp := by
    intro candidate stamp entry
    have below := sourceIntervalEntryAt_below (sourceBackendSeed_intervalPayloadBelow (ceiling := stamp) run) entry
    omega
  constructor
  · intro a b first last otherFirst otherLast leftEntry
    exact False.elim (noEntry a first leftEntry)
  · intro closed first last active entry closedEntry
    exact False.elim (noEntry closed first closedEntry)

theorem sourceRebuildScan_orderedBrackets {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited cursor localIndex : Nat}
    {node time finalTime cursorIndex : Int} {receiver : Value} {rows : List RebuildPendingRow} {previous : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (pending : SourceRebuildPendingStack before stack rows)
    (cursorOwned : before.owners cursor = some (.privateStorage 11))
    (cursorTyped : before.heap cursor = some (.array [receiver,.integer cursorIndex]))
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (brackets : SourceRebuildOrderedBrackets before.heap intervals)
    (activeOpen : SourceRebuildUnfinishedPost before.heap intervals node)
    (initialized : SourceRebuildInitializedKeyRows rows previous)
    (coverage : ∀ candidate, SourceRebuildUnfinishedPost before.heap intervals candidate →
      candidate = node ∨ ∃ row ∈ rows, row.2.1 = candidate)
    (activeAfter : SourceRebuildActiveEntryAfter before.heap intervals rows node)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited none node time
      (.reference cursor) localIndex before finalTime after) :
    SourceRebuildOrderedBrackets after.heap intervals := by
  induction run generalizing cursorIndex with
  | @skip index before after nextHeap child finalTime next guard tail ih =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have owned : none = (none : Option Nat) → ∀ address,
        Value.reference cursor = .reference address → before.owners address = some (.privateStorage 11) := by
      intro _ address equal
      simpa only [← Value.reference.inj equal] using cursorOwned
    have currentShape := sourceRebuildNext_intervalPayloadBelow storage owned shape next
    have currentBrackets := sourceRebuildNext_orderedBrackets storage owned brackets next
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    have frames := fun candidate start => (sourceRebuildNext_entryAt_iff (candidate := candidate) (start := start) storage owned next).mp
    have currentActive := sourceRebuildActiveEntryAfter_ofFrames activeAfter
      (fun row _ start => frames row.2.1 start) (frames node)
    have currentOpen := (sourceRebuildNext_unfinishedPost_iff storage owned next).mpr activeOpen
    have currentCoverage : ∀ candidate, SourceRebuildUnfinishedPost nextHeap intervals candidate →
        candidate = node ∨ ∃ row ∈ rows, row.2.1 = candidate := by
      intro candidate unfinished
      exact coverage candidate ((sourceRebuildNext_unfinishedPost_iff storage owned next).mp unfinished)
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at frame
    have currentField : readAttribute nextHeap (.reference tree) "succ" = some (.reference children) :=
      by simpa only [readAttribute,frame] using childField
    exact ih current currentPending cursorOwned (sourceRebuildNativeNext_cursorContents cursorTyped next)
      currentField currentShape currentBrackets currentOpen currentCoverage currentActive
  | @child index before after nextHeap child next guard descend =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have owned : none = (none : Option Nat) → ∀ address,
        Value.reference cursor = .reference address → before.owners address = some (.privateStorage 11) := by
      intro _ address equal
      simpa only [← Value.reference.inj equal] using cursorOwned
    have currentShape := sourceRebuildNext_intervalPayloadBelow storage owned shape next
    have currentBrackets := sourceRebuildNext_orderedBrackets storage owned brackets next
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at frame
    have currentField : readAttribute nextHeap (.reference tree) "succ" = some (.reference children) :=
      by simpa only [readAttribute,frame] using childField
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    exact sourceRebuildDescend_orderedBrackets current currentPending.owned currentField currentShape currentBrackets descend
  | @exhausted index before after nextHeap next exit =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have owned : none = (none : Option Nat) → ∀ address,
        Value.reference cursor = .reference address → before.owners address = some (.privateStorage 11) := by
      intro _ address equal
      simpa only [← Value.reference.inj equal] using cursorOwned
    have currentShape := sourceRebuildNext_intervalPayloadBelow storage owned shape next
    have currentBrackets := sourceRebuildNext_orderedBrackets storage owned brackets next
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    have frames := fun candidate start => (sourceRebuildNext_entryAt_iff (candidate := candidate) (start := start) storage owned next).mp
    have currentActive := sourceRebuildActiveEntryAfter_ofFrames activeAfter
      (fun row _ start => frames row.2.1 start) (frames node)
    have currentOpen := (sourceRebuildNext_unfinishedPost_iff storage owned next).mpr activeOpen
    have currentCoverage : ∀ candidate, SourceRebuildUnfinishedPost nextHeap intervals candidate →
        candidate = node ∨ ∃ row ∈ rows, row.2.1 = candidate := by
      intro candidate unfinished
      exact coverage candidate ((sourceRebuildNext_unfinishedPost_iff storage owned next).mp unfinished)
    exact sourceRebuildExitClock_orderedBrackets current currentShape currentBrackets currentOpen
      initialized currentCoverage currentActive exit

end LNF.Reducible.DfsD3
