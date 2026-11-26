module

public import LNF.Reducible.SourceRebuildIntervalValidEntry
import LNF.Reducible.SourceRebuildScanConstructedKeys
import LNF.Reducible.SourceRebuildTraversalGraph

public section

/-! Strict timestamp ceilings through actual owned iterator, descent and scan.
The private native cursor is disjoint from interval cells by checked ownership. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildNext_intervalValidBelow {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph index : Nat} {order : Option Nat}
    {pre : Value} {node : Option Int} {ceiling : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : order = none → ∀ address, pre = .reference address →
      before.owners address = some (.privateStorage 11))
    (shape : SourceIntervalPayloadValidBelowShape before.heap intervals ceiling)
    (run : SourceRebuildNextRun order pre index before.heap node after) :
    SourceIntervalPayloadValidBelowShape after intervals ceiling := by
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    obtain ⟨clock⟩ := storage.core.clock
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have typed := clock.intervalHeap
    rw [← same] at typed
    have dictionaryFrame := arrayMutation_dictionary _ _ (arraySet_mutation advance) _ _ _ typed
    have actual := advance
    cases pre <;> try simp [arraySet] at advance
    rename_i cursor
    intro candidate value read
    have previous : readSubscript before.heap (.reference intervals) (.integer candidate) = some value :=
      by simpa only [readSubscript,dictionaryFrame] using read
    obtain ⟨address,start,post,reference,array,startBound,postBound⟩ := shape candidate value previous
    obtain ⟨ownedAddress,ownedReference,cellOwned⟩ := clock.cellsOwned candidate value previous
    have equal : ownedAddress = address := Value.reference.inj (ownedReference.symm.trans reference)
    subst ownedAddress
    have different := storage_roles_separate before.owners address cursor
      (.intervalList candidate) (.privateStorage 11) cellOwned (owned mode cursor rfl) (by intro equal; cases equal)
    have preserved : after address = before.heap address := by
      cases cursorTyped : before.heap cursor <;> simp [cursorTyped] at advance
      rename_i object
      cases object <;> try simp at advance
      rw [arraySet_result cursorTyped actual]
      exact replaceObject_other _ _ _ _ different
    exact ⟨address,start,post,reference,preserved.trans array,startBound,postBound⟩
  | nativeDone => exact shape
  | sortedYield => exact shape
  | sortedDone => exact shape

theorem sourceRebuildDescend_intervalValidBelow {before after : OwnedHeap}
    {tree children intervals reverse graph stack : Nat} {parent child ceiling : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (shape : SourceIntervalPayloadValidBelowShape before.heap intervals ceiling)
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    SourceIntervalPayloadValidBelowShape after.heap intervals ceiling := by
  have dictionaryFrame := sourceRebuildDescend_intervalDictionaryFrame storage run
  obtain ⟨clock⟩ := storage.core.clock
  intro candidate value read
  have previous : readSubscript before.heap (.reference intervals) (.integer candidate) = some value :=
    by simpa only [readSubscript,dictionaryFrame] using read
  obtain ⟨address,start,post,reference,typed,startBound,postBound⟩ := shape candidate value previous
  obtain ⟨ownedAddress,ownedReference,owned⟩ := clock.cellsOwned candidate value previous
  have same : ownedAddress = address := Value.reference.inj (ownedReference.symm.trans reference)
  subst ownedAddress
  have current := sourceRebuildDescend_existingIntervalPayloadFrame storage stackOwned owned typed childField run
  exact ⟨address,start,post,reference,current.2,startBound,postBound⟩

theorem sourceRebuildScan_intervalValidBelow {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited : Nat} {order : Option Nat}
    {node time finalTime : Int} {pre : Value} {index : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (owned : order = none → ∀ address, pre = .reference address →
      before.owners address = some (.privateStorage 11))
    (shape : SourceIntervalPayloadValidBelowShape before.heap intervals time)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited order
      node time pre index before finalTime after) : SourceIntervalPayloadValidBelowShape after.heap intervals finalTime := by
  induction run with
  | @skip index before after nextHeap child finalTime next guard tail ih =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have currentOwner := maintainedHistory_existingOwner storage stackOwned history
    obtain ⟨entries,keys,typed⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame typed history
    dsimp only at frame
    have currentField : readAttribute nextHeap (.reference tree) "succ" = some (.reference children) :=
      by simpa only [readAttribute,frame] using childField
    exact ih current currentOwner currentField owned (sourceRebuildNext_intervalValidBelow storage owned shape next)
  | @child index before after nextHeap child next guard descend =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have currentOwner := maintainedHistory_existingOwner storage stackOwned history
    obtain ⟨entries,keys,typed⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame typed history
    dsimp only at frame
    have currentField : readAttribute nextHeap (.reference tree) "succ" = some (.reference children) :=
      by simpa only [readAttribute,frame] using childField
    exact sourceRebuildDescend_intervalValidBelow current currentOwner currentField
      (sourceRebuildNext_intervalValidBelow storage owned shape next) descend
  | exhausted next exit =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    exact sourceRebuildExitClock_intervalValidBelow (maintainedHistory_projection storage history)
      (sourceRebuildNext_intervalValidBelow storage owned shape next) exit

end LNF.Reducible.DfsD3
