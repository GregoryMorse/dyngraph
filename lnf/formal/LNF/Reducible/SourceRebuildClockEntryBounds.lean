module

public import LNF.Reducible.SourceRebuildIntervalNonnegativeLoop

public section

/-! Actual entry/exit/prepare advance strict interval timestamp upper bounds.
    These finite clock transitions are necessary for Jungle event uniqueness
    and parent_pre strictness. Native iterator ownership and loop propagation
    remain separate; no desired output bounds are assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SourceIntervalPayloadBelow (heap : Heap) (value : Value) (ceiling : Int) : Prop :=
  ∃ address start post, value = .reference address ∧
    heap address = some (.array [.integer start,sourceIntervalPostValue post]) ∧
      start < ceiling ∧ (∀ stamp, post = some stamp → stamp < ceiling)

@[expose] def SourceIntervalPayloadBelowShape (heap : Heap) (intervals : Nat) (ceiling : Int) : Prop :=
  ∀ node value, readSubscript heap (.reference intervals) (.integer node) = some value →
    SourceIntervalPayloadBelow heap value ceiling

theorem arraySet_sourceIntervalPayloadBelow {heap after : Heap} {receiver value : Value} {time ceiling : Int}
    (payload : SourceIntervalPayloadBelow heap value ceiling)
    (bound : time < ceiling)
    (run : arraySet heap receiver 1 (.integer time) = some after) : SourceIntervalPayloadBelow after value ceiling := by
  obtain ⟨address,start,post,reference,typed,startBound,postBound⟩ := payload
  subst value
  cases receiver <;> try simp [arraySet] at run
  rename_i target
  by_cases same : target = address
  · subst target
    rw [arraySet_result typed run]
    exact ⟨address,start,some time,rfl,by simp [replaceObject,sourceIntervalPostValue],startBound,by intro stamp equal; cases equal; exact bound⟩
  · have actual := run
    cases targetTyped : heap target <;> simp [targetTyped] at run
    rename_i object
    cases object <;> try simp at run
    rw [arraySet_result targetTyped actual]
    exact ⟨address,start,post,rfl,(replaceObject_other _ _ _ _ (Ne.symm same)).trans typed,startBound,postBound⟩

private theorem payload_arrayFrame {heap after : Heap} {value : Value} {ceiling : Int}
    (payload : SourceIntervalPayloadBelow heap value ceiling)
    (frame : ∀ address values, heap address = some (.array values) → after address = heap address) :
    SourceIntervalPayloadBelow after value ceiling := by
  obtain ⟨address,start,post,reference,typed,startBound,postBound⟩ := payload
  exact ⟨address,start,post,reference,(frame _ _ typed).trans typed,startBound,postBound⟩

theorem sourceIntervalPayloadBelowShape_mono {heap : Heap} {intervals : Nat} {first second : Int}
    (shape : SourceIntervalPayloadBelowShape heap intervals first) (bound : first ≤ second) :
    SourceIntervalPayloadBelowShape heap intervals second := by
  intro node value read
  obtain ⟨address,start,post,reference,typed,startBound,postBound⟩ := shape node value read
  exact ⟨address,start,post,reference,typed,by omega,
    by intro stamp equal; have old := postBound stamp equal; omega⟩

private theorem shape_frame {heap after : Heap} {intervals : Nat} {ceiling : Int}
    (shape : SourceIntervalPayloadBelowShape heap intervals ceiling)
    (dictionaryFrame : after intervals = heap intervals)
    (arrayFrame : ∀ address values, heap address = some (.array values) → after address = heap address) :
    SourceIntervalPayloadBelowShape after intervals ceiling := by
  intro node value read
  have previous : readSubscript heap (.reference intervals) (.integer node) = some value :=
    by simpa only [readSubscript,dictionaryFrame] using read
  obtain ⟨address,start,post,reference,typed,startBound,postBound⟩ := shape node value previous
  exact ⟨address,start,post,reference,(arrayFrame _ _ typed).trans typed,startBound,postBound⟩

private theorem dictionaryWrite_otherKey {heap after : Heap} {dictionary : Nat}
    {key other : Int} {value : Value} (different : other ≠ key)
    (run : dictionaryWrite heap (.reference dictionary) key value = some after) :
    readSubscript after (.reference dictionary) (.integer other) =
      readSubscript heap (.reference dictionary) (.integer other) := by
  cases typed : heap dictionary <;> simp [dictionaryWrite,typed] at run
  rename_i object
  cases object <;> try simp at run
  cases run
  simp [readSubscript,replaceObject,typed,different]


private theorem store_shape {before after : OwnedHeap} {intervals cell : Nat} {node time ceiling : Int}
    {entries : Int → Option Value} {keys : List Int}
    (bound : time < ceiling)
    (typed : before.heap intervals = some (.dictionary entries keys))
    (shape : SourceIntervalPayloadBelowShape before.heap intervals ceiling)
    (run : OwnedArrayStoreRun before (.reference intervals) node cell (.intervalList node)
      [.integer time,.none] after) : SourceIntervalPayloadBelowShape after.heap intervals ceiling := by
  have pointer := ownedArrayStore_pointer run
  have newValues := ownedArrayStore_values run
  cases run with
  | store allocate assign =>
    have dictionaryFrame := allocateOwned_existingObjects allocate _ _ typed
    intro candidate value read
    by_cases same : candidate = node
    · subst candidate
      have equal := Option.some.inj (read.symm.trans pointer)
      exact ⟨cell,time,none,equal,by simpa only [sourceIntervalPostValue] using newValues,bound,by intro stamp equal; cases equal⟩
    · have assignFrame := dictionaryWrite_otherKey same assign
      have previous : readSubscript before.heap (.reference intervals) (.integer candidate) = some value := by
        have allocatedRead := assignFrame.symm.trans read
        simpa only [readSubscript,dictionaryFrame] using allocatedRead
      obtain ⟨address,start,post,reference,array,startBound,postBound⟩ := shape candidate value previous
      have allocatedArray := (allocateOwned_existingObjects allocate _ _ array).trans array
      have afterArray := (dictionaryWrite_array_frame allocatedArray assign).trans allocatedArray
      exact ⟨address,start,post,reference,afterArray,startBound,postBound⟩

theorem sourceRebuildEnterClock_intervalPayloadBelow {before after : OwnedHeap}
    {tree children intervals reverse graph visited : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    SourceIntervalPayloadBelowShape after.heap intervals (time + 1) := by
  cases run with
  | @enter visitedHeap afterHeap intervalled cell visit interval reverseWrite =>
    obtain ⟨clock⟩ := storage.core.clock
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have typed := clock.intervalHeap
    rw [← same] at typed
    have dictionaryFrame : visitedHeap intervals = before.heap intervals := by
      rcases rebuildVisitedInsert_primitive visit with equal | mutation
      · rw [equal]
      · cases mutation with
        | change setTyped =>
          exact replaceObject_other _ _ _ _ (by
            intro equal
            have incompatible := setTyped.symm.trans ((congrArg before.heap equal).symm.trans typed)
            cases incompatible)
    have arrayFrame : ∀ address values, before.heap address = some (.array values) → visitedHeap address = before.heap address := by
      intro address values array
      rcases rebuildVisitedInsert_primitive visit with equal | mutation
      · rw [equal]
      · cases mutation with
        | change setTyped =>
          exact replaceObject_other _ _ _ _ (by
            intro equal
            have incompatible := setTyped.symm.trans ((congrArg before.heap equal).symm.trans array)
            cases incompatible)
    have previousBound := sourceIntervalPayloadBelowShape_mono shape (show time ≤ time + 1 by omega)
    have visitedShape := shape_frame previousBound dictionaryFrame arrayFrame
    have storedShape := store_shape (show time < time + 1 by omega) (dictionaryFrame.trans typed) visitedShape interval
    have visitedStorage := maintainedHistory_projection storage (rebuildVisitedInsert_history visit)
    have intervalStorage := maintainedStorage_intervalStore visitedStorage interval
    obtain ⟨currentClock⟩ := intervalStorage.core.clock
    have currentIntervals : intervals = currentClock.intervalAddress := Value.reference.inj currentClock.intervalReference
    have currentReverse : reverse = currentClock.reverseAddress := Value.reference.inj currentClock.reverseReference
    have write := reverseWrite
    rw [currentReverse] at write
    have lastFrame := dictionaryWrite_other_owner_frame currentClock.reverseOwned currentClock.intervalOwned (by decide) write
    rw [← currentIntervals] at lastFrame
    exact shape_frame storedShape lastFrame (fun _ _ array => dictionaryWrite_array_frame array reverseWrite)

theorem sourceRebuildPrepare_intervalPayloadBelow {before after : OwnedHeap}
    {tree children intervals reverse graph allsources visited : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre prepared : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre
      before prepared nextTime after) : SourceIntervalPayloadBelowShape after.heap intervals nextTime := by
  cases run with
  | fresh pending clock iterator =>
    have enteredShape := sourceRebuildEnterClock_intervalPayloadBelow storage shape clock
    have enteredStorage := maintainedHistory_projection storage (sourceRebuildEnterClock_history storage clock)
    obtain ⟨timestamp⟩ := enteredStorage.core.clock
    have same : intervals = timestamp.intervalAddress := Value.reference.inj timestamp.intervalReference
    have typed := timestamp.intervalHeap
    rw [← same] at typed
    cases iterator with
    | native mode source allocate =>
      exact shape_frame enteredShape (allocateOwned_existingObjects allocate _ _ typed)
        (fun _ _ array => allocateOwned_existingObjects allocate _ _ array)
    | sorted mode source keys enumeration allocate =>
      exact shape_frame enteredShape (allocateOwned_existingObjects allocate _ _ typed)
        (fun _ _ array => allocateOwned_existingObjects allocate _ _ array)
  | resume initialized => exact shape

theorem sourceRebuildExitClock_intervalPayloadBelow {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    SourceIntervalPayloadBelowShape after.heap intervals (time + 1) := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  cases run with
  | exit lookup slot reverseWrite =>
    have frame := timestampHeapRun_interval_frame clock (.write lookup slot reverseWrite)
    rw [← same] at frame
    intro candidate value read
    have previous : readSubscript before.heap (.reference intervals) (.integer candidate) = some value :=
      by simpa only [readSubscript,frame] using read
    have weakened := sourceIntervalPayloadBelowShape_mono shape (show time ≤ time + 1 by omega)
    have slotted := arraySet_sourceIntervalPayloadBelow (weakened candidate value previous) (show time < time + 1 by omega) slot
    exact payload_arrayFrame slotted (fun _ _ typed => dictionaryWrite_array_frame typed reverseWrite)


end LNF.Reducible.DfsD3
