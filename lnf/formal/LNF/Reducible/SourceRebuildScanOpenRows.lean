module

public import LNF.Reducible.SourceRebuildPendingOpenRows
public import LNF.Reducible.SourceRebuildPendingDistinct
import LNF.Reducible.SourceRebuildSemanticNext

public section

/-! Actual native scan pushes the active open row, leaves the fresh None tuple
    uninitialized, and closes only the active row on exit. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildScan_pendingOpenRows {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited cursor localIndex : Nat}
    {node time finalTime cursorIndex : Int} {receiver : Value} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (pending : SourceRebuildPendingStack before stack rows)
    (cursorOwned : before.owners cursor = some (.privateStorage 11))
    (cursorTyped : before.heap cursor = some (.array [receiver,.integer cursorIndex]))
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (openRows : SourceRebuildPendingOpenRows before.heap intervals rows)
    (activeOpen : SourceRebuildUnfinishedPost before.heap intervals node)
    (activeAbsent : node ∉ rows.map (fun row => row.2.1))
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited none node time
      (.reference cursor) localIndex before finalTime after) :
    ∃ finalRows, SourceRebuildPendingStack after stack finalRows ∧
      SourceRebuildPendingOpenRows after.heap intervals finalRows := by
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
    exact ih current currentPending cursorOwned currentCursor
      (by simpa only [readAttribute,frame] using childField)
      (fun row member ready => (sourceRebuildNext_unfinishedPost_iff storage owned next).mpr (openRows row member ready))
      ((sourceRebuildNext_unfinishedPost_iff storage owned next).mpr activeOpen)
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
    refine ⟨_,finalPending,?_⟩
    intro row member ready
    rcases List.mem_append.mp member with old | new
    · exact sourceRebuildDescend_preservesUnfinishedPost current currentPending.owned currentField descend
        ((sourceRebuildNext_unfinishedPost_iff storage owned next).mpr (openRows row old ready))
    · simp at new
      rcases new with equal | equal
      · subst row
        exact sourceRebuildDescend_preservesUnfinishedPost current currentPending.owned currentField descend
          ((sourceRebuildNext_unfinishedPost_iff storage owned next).mpr activeOpen)
      · subst row
        exact False.elim (ready rfl)
  | @exhausted index before after nextHeap next exit =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    have owned : none = (none : Option Nat) → ∀ address,
        Value.reference cursor = .reference address → before.owners address = some (.privateStorage 11) := by
      intro _ address equal
      simpa only [← Value.reference.inj equal] using cursorOwned
    refine ⟨rows,sourceRebuildPendingStack_exitClock current currentPending exit,?_⟩
    intro row member ready
    have different : row.2.1 ≠ node := by
      intro equal
      exact activeAbsent (List.mem_map.mpr ⟨row,member,equal⟩)
    exact sourceRebuildExitClock_preservesOtherUnfinishedPost current different exit
      ((sourceRebuildNext_unfinishedPost_iff storage owned next).mpr (openRows row member ready))

theorem sourceRebuildPendingStack_popPrepareOpenRows {before after : OwnedHeap} {popped : Heap}
    {tree children intervals reverse graph stack allsources visited : Nat} {node time nextTime : Int}
    {value pre cursor : Value} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (pending : SourceRebuildPendingStack before stack rows)
    (unique : SourceRebuildPendingDistinct rows)
    (openRows : SourceRebuildPendingOpenRows before.heap intervals rows)
    (pop : arrayPopLast before.heap (.reference stack) = some (value,popped))
    (nodeRead : readSubscript popped value (.integer 0) = some (.integer node))
    (preRead : readSubscript popped value (.integer 1) = some pre)
    (prepare : SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
      ⟨popped,before.owners⟩ cursor nextTime after) :
    ∃ prior tuple, rows = prior ++ [(tuple,node,pre)] ∧ value = .reference tuple ∧
      SourceRebuildPendingStack after stack prior ∧ SourceRebuildPendingDistinct prior ∧
      node ∉ prior.map (fun row => row.2.1) ∧
      SourceRebuildPendingOpenRows after.heap intervals prior ∧ SourceRebuildUnfinishedPost after.heap intervals node := by
  obtain ⟨prior,tuple,split,equal,poppedPending,_⟩ := sourceRebuildPendingStack_pop pending pop nodeRead preRead
  obtain ⟨prefixUnique,activeAbsent⟩ := sourceRebuildPendingDistinct_pop split unique
  have poppedStorage := maintainedStorage_array storage (rebuildArrayPop_mutation pop)
  have prefixOpen : SourceRebuildPendingOpenRows popped intervals prior := by
    intro row member ready
    exact (sourceRebuildPop_unfinishedPost_iff storage pending.owned pop).mpr
      (openRows row (by simp [split,member]) ready)
  have activeOpen : pre ≠ .none → SourceRebuildUnfinishedPost popped intervals node := by
    intro ready
    exact (sourceRebuildPop_unfinishedPost_iff storage pending.owned pop).mpr
      (openRows (tuple,node,pre) (by simp [split]) ready)
  obtain ⟨afterOpen,afterActive⟩ := sourceRebuildPendingOpenRows_prepare poppedStorage prefixOpen activeAbsent activeOpen prepare
  exact ⟨prior,tuple,split,equal,sourceRebuildPendingStack_prepare poppedPending prepare,
    prefixUnique,activeAbsent,afterOpen,afterActive⟩

end LNF.Reducible.DfsD3
