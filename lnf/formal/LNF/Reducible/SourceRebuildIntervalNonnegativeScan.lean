module

public import LNF.Reducible.SourceRebuildIntervalPayloadShape
import LNF.Reducible.SourceRebuildTraversalGraph

public section

/-! Actual scan preserves nonnegative interval starts and optional posts.
Time nonnegativity is a BEFORE invariant; final payload bounds are outputs. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SourceIntervalPayloadNonnegative (heap : Heap) (value : Value) : Prop :=
  ∃ address start post, value = .reference address ∧
    heap address = some (.array [.integer start,sourceIntervalPostValue post]) ∧
      0 ≤ start ∧ (∀ stamp, post = some stamp → 0 ≤ stamp)

@[expose] def SourceIntervalPayloadNonnegativeShape (heap : Heap) (intervals : Nat) : Prop :=
  ∀ node value, readSubscript heap (.reference intervals) (.integer node) = some value →
    SourceIntervalPayloadNonnegative heap value

theorem arraySet_sourceIntervalPayloadNonnegative {heap after : Heap} {receiver value : Value} {time : Int}
    (payload : SourceIntervalPayloadNonnegative heap value)
    (nonnegative : 0 ≤ time)
    (run : arraySet heap receiver 1 (.integer time) = some after) : SourceIntervalPayloadNonnegative after value := by
  obtain ⟨address,start,post,reference,typed,startBound,postBound⟩ := payload
  subst value
  cases receiver <;> try simp [arraySet] at run
  rename_i target
  by_cases same : target = address
  · subst target
    rw [arraySet_result typed run]
    exact ⟨address,start,some time,rfl,by simp [replaceObject,sourceIntervalPostValue],startBound,by intro stamp equal; cases equal; exact nonnegative⟩
  · have actual := run
    cases targetTyped : heap target <;> simp [targetTyped] at run
    rename_i object
    cases object <;> try simp at run
    rw [arraySet_result targetTyped actual]
    exact ⟨address,start,post,rfl,(replaceObject_other _ _ _ _ (Ne.symm same)).trans typed,startBound,postBound⟩

private theorem payload_arrayFrame {heap after : Heap} {value : Value}
    (payload : SourceIntervalPayloadNonnegative heap value)
    (frame : ∀ address values, heap address = some (.array values) → after address = heap address) :
    SourceIntervalPayloadNonnegative after value := by
  obtain ⟨address,start,post,reference,typed,startBound,postBound⟩ := payload
  exact ⟨address,start,post,reference,(frame _ _ typed).trans typed,startBound,postBound⟩

private theorem dictionary_typed {before : OwnedHeap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph) :
    ∃ entries keys, before.heap intervals = some (.dictionary entries keys) := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  exact ⟨clock.intervalEntries,clock.intervalOrder,by simpa only [same] using clock.intervalHeap⟩

theorem sourceRebuildNext_intervalPayloadNonnegative {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph index : Nat} {order : Option Nat} {pre : Value} {node : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadNonnegativeShape before.heap intervals)
    (run : SourceRebuildNextRun order pre index before.heap node after) : SourceIntervalPayloadNonnegativeShape after intervals := by
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    obtain ⟨entries,keys,typed⟩ := dictionary_typed storage
    have frame := arrayMutation_dictionary _ _ (arraySet_mutation advance) _ _ _ typed
    intro candidate value read
    have previous : readSubscript before.heap (.reference intervals) (.integer candidate) = some value :=
      by simpa only [readSubscript,frame] using read
    exact arraySet_sourceIntervalPayloadNonnegative (shape candidate value previous) (by omega) advance
  | nativeDone => exact shape
  | sortedYield => exact shape
  | sortedDone => exact shape

theorem sourceRebuildDescend_intervalPayloadNonnegative {before after : OwnedHeap}
    {tree children intervals reverse graph stack : Nat} {parent child : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (shape : SourceIntervalPayloadNonnegativeShape before.heap intervals)
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    SourceIntervalPayloadNonnegativeShape after.heap intervals := by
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

theorem sourceRebuildExitClock_intervalPayloadNonnegative {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {node time : Int}
    (nonnegative : 0 ≤ time)
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadNonnegativeShape before.heap intervals)
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    SourceIntervalPayloadNonnegativeShape after.heap intervals := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  cases run with
  | exit lookup slot reverseWrite =>
    have frame := timestampHeapRun_interval_frame clock (.write lookup slot reverseWrite)
    rw [← same] at frame
    intro candidate value read
    have previous : readSubscript before.heap (.reference intervals) (.integer candidate) = some value :=
      by simpa only [readSubscript,frame] using read
    have slotted := arraySet_sourceIntervalPayloadNonnegative (shape candidate value previous) nonnegative slot
    exact payload_arrayFrame slotted (fun _ _ typed => dictionaryWrite_array_frame typed reverseWrite)

theorem sourceRebuildScan_intervalPayloadNonnegative {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited : Nat} {order : Option Nat}
    {node time finalTime : Int} {pre : Value} {index : Nat}
    (nonnegative : 0 ≤ time)
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (shape : SourceIntervalPayloadNonnegativeShape before.heap intervals)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited order
      node time pre index before finalTime after) : SourceIntervalPayloadNonnegativeShape after.heap intervals := by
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
    exact ih current currentOwner currentField (sourceRebuildNext_intervalPayloadNonnegative storage shape next)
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
    exact sourceRebuildDescend_intervalPayloadNonnegative current currentOwner currentField
      (sourceRebuildNext_intervalPayloadNonnegative storage shape next) descend
  | exhausted next exit =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    exact sourceRebuildExitClock_intervalPayloadNonnegative nonnegative (maintainedHistory_projection storage history)
      (sourceRebuildNext_intervalPayloadNonnegative storage shape next) exit

end LNF.Reducible.DfsD3
