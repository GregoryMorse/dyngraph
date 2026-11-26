module

public import LNF.Reducible.SourceRebuildIntervalPayloadFrames
import LNF.Reducible.SourceRebuildTraversalGraph

public section

/-! Native two-slot payload shape through actual scan. The optional post is
None at entry and an integer after exit; completed-post coverage is separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceIntervalPostValue : Option Int → Value
  | none => .none
  | some time => .integer time

@[expose] def SourceIntervalPayload (heap : Heap) (value : Value) : Prop :=
  ∃ address start post, value = .reference address ∧
    heap address = some (.array [.integer start,sourceIntervalPostValue post])

@[expose] def SourceIntervalPayloadShape (heap : Heap) (intervals : Nat) : Prop :=
  ∀ node value, readSubscript heap (.reference intervals) (.integer node) = some value →
    SourceIntervalPayload heap value

theorem arraySet_sourceIntervalPayload {heap after : Heap} {receiver value : Value} {time : Int}
    (payload : SourceIntervalPayload heap value)
    (run : arraySet heap receiver 1 (.integer time) = some after) : SourceIntervalPayload after value := by
  obtain ⟨address,start,post,reference,typed⟩ := payload
  subst value
  cases receiver <;> try simp [arraySet] at run
  rename_i target
  by_cases same : target = address
  · subst target
    rw [arraySet_result typed run]
    exact ⟨address,start,some time,rfl,by simp [replaceObject,sourceIntervalPostValue]⟩
  · have actual := run
    cases targetTyped : heap target <;> simp [targetTyped] at run
    rename_i object
    cases object <;> try simp at run
    rw [arraySet_result targetTyped actual]
    exact ⟨address,start,post,rfl,(replaceObject_other _ _ _ _ (Ne.symm same)).trans typed⟩

private theorem payload_arrayFrame {heap after : Heap} {value : Value}
    (payload : SourceIntervalPayload heap value)
    (frame : ∀ address values, heap address = some (.array values) → after address = heap address) :
    SourceIntervalPayload after value := by
  obtain ⟨address,start,post,reference,typed⟩ := payload
  exact ⟨address,start,post,reference,(frame _ _ typed).trans typed⟩

private theorem dictionary_typed {before : OwnedHeap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph) :
    ∃ entries keys, before.heap intervals = some (.dictionary entries keys) := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  exact ⟨clock.intervalEntries,clock.intervalOrder,by simpa only [same] using clock.intervalHeap⟩

theorem sourceRebuildNext_intervalPayloadShape {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph index : Nat} {order : Option Nat} {pre : Value} {node : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadShape before.heap intervals)
    (run : SourceRebuildNextRun order pre index before.heap node after) : SourceIntervalPayloadShape after intervals := by
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    obtain ⟨entries,keys,typed⟩ := dictionary_typed storage
    have frame := arrayMutation_dictionary _ _ (arraySet_mutation advance) _ _ _ typed
    intro candidate value read
    have previous : readSubscript before.heap (.reference intervals) (.integer candidate) = some value :=
      by simpa only [readSubscript,frame] using read
    exact arraySet_sourceIntervalPayload (shape candidate value previous) advance
  | nativeDone => exact shape
  | sortedYield => exact shape
  | sortedDone => exact shape

theorem sourceRebuildDescend_intervalPayloadShape {before after : OwnedHeap}
    {tree children intervals reverse graph stack : Nat} {parent child : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (shape : SourceIntervalPayloadShape before.heap intervals)
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    SourceIntervalPayloadShape after.heap intervals := by
  have dictionaryFrame := sourceRebuildDescend_intervalDictionaryFrame storage run
  obtain ⟨clock⟩ := storage.core.clock
  intro candidate value read
  have previous : readSubscript before.heap (.reference intervals) (.integer candidate) = some value :=
    by simpa only [readSubscript,dictionaryFrame] using read
  obtain ⟨address,start,post,reference,typed⟩ := shape candidate value previous
  obtain ⟨ownedAddress,ownedReference,owned⟩ := clock.cellsOwned candidate value previous
  have same : ownedAddress = address := Value.reference.inj (ownedReference.symm.trans reference)
  subst ownedAddress
  have current := sourceRebuildDescend_existingIntervalPayloadFrame storage stackOwned owned typed childField run
  exact ⟨address,start,post,reference,current.2⟩

theorem sourceRebuildExitClock_intervalPayloadShape {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadShape before.heap intervals)
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    SourceIntervalPayloadShape after.heap intervals := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  cases run with
  | exit lookup slot reverseWrite =>
    have frame := timestampHeapRun_interval_frame clock (.write lookup slot reverseWrite)
    rw [← same] at frame
    intro candidate value read
    have previous : readSubscript before.heap (.reference intervals) (.integer candidate) = some value :=
      by simpa only [readSubscript,frame] using read
    have slotted := arraySet_sourceIntervalPayload (shape candidate value previous) slot
    exact payload_arrayFrame slotted (fun _ _ typed => dictionaryWrite_array_frame typed reverseWrite)

theorem sourceRebuildScan_intervalPayloadShape {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited : Nat} {order : Option Nat}
    {node time finalTime : Int} {pre : Value} {index : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (shape : SourceIntervalPayloadShape before.heap intervals)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited order
      node time pre index before finalTime after) : SourceIntervalPayloadShape after.heap intervals := by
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
    exact ih current currentOwner currentField (sourceRebuildNext_intervalPayloadShape storage shape next)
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
    exact sourceRebuildDescend_intervalPayloadShape current currentOwner currentField
      (sourceRebuildNext_intervalPayloadShape storage shape next) descend
  | exhausted next exit =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    exact sourceRebuildExitClock_intervalPayloadShape (maintainedHistory_projection storage history)
      (sourceRebuildNext_intervalPayloadShape storage shape next) exit

end LNF.Reducible.DfsD3
