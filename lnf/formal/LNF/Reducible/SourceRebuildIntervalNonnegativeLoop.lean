module

public import LNF.Reducible.SourceRebuildIntervalNonnegativeScan
import LNF.Reducible.SourceRebuildTimeBounds

public section

/-! Actual entry establishes nonnegative native interval payloads;
preparation, scan and finite while preserve bounds from initial time. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem shape_frame {heap after : Heap} {intervals : Nat}
    (shape : SourceIntervalPayloadNonnegativeShape heap intervals)
    (dictionaryFrame : after intervals = heap intervals)
    (arrayFrame : ∀ address values, heap address = some (.array values) → after address = heap address) :
    SourceIntervalPayloadNonnegativeShape after intervals := by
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


private theorem store_shape {before after : OwnedHeap} {intervals cell : Nat} {node time : Int}
    {entries : Int → Option Value} {keys : List Int}
    (nonnegative : 0 ≤ time)
    (typed : before.heap intervals = some (.dictionary entries keys))
    (shape : SourceIntervalPayloadNonnegativeShape before.heap intervals)
    (run : OwnedArrayStoreRun before (.reference intervals) node cell (.intervalList node)
      [.integer time,.none] after) : SourceIntervalPayloadNonnegativeShape after.heap intervals := by
  have pointer := ownedArrayStore_pointer run
  have newValues := ownedArrayStore_values run
  cases run with
  | store allocate assign =>
    have dictionaryFrame := allocateOwned_existingObjects allocate _ _ typed
    intro candidate value read
    by_cases same : candidate = node
    · subst candidate
      have equal := Option.some.inj (read.symm.trans pointer)
      exact ⟨cell,time,none,equal,by simpa only [sourceIntervalPostValue] using newValues,nonnegative,by intro stamp equal; cases equal⟩
    · have assignFrame := dictionaryWrite_otherKey same assign
      have previous : readSubscript before.heap (.reference intervals) (.integer candidate) = some value := by
        have allocatedRead := assignFrame.symm.trans read
        simpa only [readSubscript,dictionaryFrame] using allocatedRead
      obtain ⟨address,start,post,reference,array,startBound,postBound⟩ := shape candidate value previous
      have allocatedArray := (allocateOwned_existingObjects allocate _ _ array).trans array
      have afterArray := (dictionaryWrite_array_frame allocatedArray assign).trans allocatedArray
      exact ⟨address,start,post,reference,afterArray,startBound,postBound⟩

theorem sourceRebuildEnterClock_intervalPayloadNonnegative {before after : OwnedHeap}
    {tree children intervals reverse graph visited : Nat} {node time : Int}
    (nonnegative : 0 ≤ time)
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadNonnegativeShape before.heap intervals)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    SourceIntervalPayloadNonnegativeShape after.heap intervals := by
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
    have visitedShape := shape_frame shape dictionaryFrame arrayFrame
    have storedShape := store_shape nonnegative (dictionaryFrame.trans typed) visitedShape interval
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

theorem sourceRebuildPrepare_intervalPayloadNonnegative {before after : OwnedHeap}
    {tree children intervals reverse graph allsources visited : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre prepared : Value}
    (nonnegative : 0 ≤ time)
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadNonnegativeShape before.heap intervals)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre
      before prepared nextTime after) : SourceIntervalPayloadNonnegativeShape after.heap intervals := by
  cases run with
  | fresh pending clock iterator =>
    have enteredShape := sourceRebuildEnterClock_intervalPayloadNonnegative nonnegative storage shape clock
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

private theorem pop_shape {before : OwnedHeap} {after : Heap} {value : Value}
    {tree children intervals reverse graph stack : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (shape : SourceIntervalPayloadNonnegativeShape before.heap intervals)
    (run : arrayPopLast before.heap (.reference stack) = some (value,after)) : SourceIntervalPayloadNonnegativeShape after intervals := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  have typed := clock.intervalHeap
  rw [← same] at typed
  have dictionaryFrame := arrayMutation_dictionary _ _ (rebuildArrayPop_mutation run) _ _ _ typed
  intro candidate cell read
  have previous : readSubscript before.heap (.reference intervals) (.integer candidate) = some cell :=
    by simpa only [readSubscript,dictionaryFrame] using read
  obtain ⟨address,start,post,reference,array,startBound,postBound⟩ := shape candidate cell previous
  obtain ⟨ownedAddress,ownedReference,owned⟩ := clock.cellsOwned candidate cell previous
  have equal : ownedAddress = address := Value.reference.inj (ownedReference.symm.trans reference)
  subst ownedAddress
  have different := storage_roles_separate before.owners address stack (.intervalList candidate)
    privateStackRole owned stackOwned (by simp [privateStackRole])
  have frame := callerArrayPop_addressFrame different run
  exact ⟨address,start,post,reference,frame.trans array,startBound,postBound⟩

theorem sourceRebuildWhile_intervalPayloadNonnegative {before after : OwnedHeap}
    {tree children intervals reverse graph allsources stack visited : Nat} {order : Option Nat}
    {time finalTime : Int}
    (nonnegative : 0 ≤ time)
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (shape : SourceIntervalPayloadNonnegativeShape before.heap intervals)
    (run : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited order
      time before finalTime after) : SourceIntervalPayloadNonnegativeShape after.heap intervals := by
  induction run with
  | done => exact shape
  | @step before prepared iterated after popped tuple pre nextPre size node time preparedTime nextTime finalTime
      length nonzero pop nodeRead preRead prepare scan tail ih =>
    have mutation := rebuildArrayPop_mutation pop
    have poppedStorage := maintainedStorage_array storage mutation
    have poppedShape := pop_shape storage stackOwned shape pop
    have poppedField : readAttribute popped (.reference tree) "succ" = some (.reference children) :=
      (arrayMutation_attribute_read _ _ mutation _ _).trans childField
    have preparedShape := sourceRebuildPrepare_intervalPayloadNonnegative nonnegative poppedStorage poppedShape prepare
    have prepares := sourceRebuildPrepare_history poppedStorage prepare
    have preparedStorage := maintainedHistory_projection poppedStorage prepares
    have preparedOwner := maintainedHistory_existingOwner poppedStorage stackOwned prepares
    obtain ⟨attributes,keys,typed⟩ := poppedStorage.core.fields.attributes
    have prepareFrame := maintainedHistory_attributeFrame typed prepares
    have preparedField : readAttribute prepared.heap (.reference tree) "succ" = some (.reference children) :=
      by simpa only [readAttribute,prepareFrame] using poppedField
    have preparedNonnegative : 0 ≤ preparedTime := by
      have formula := sourceRebuildPrepare_timeCases prepare
      split at formula <;> omega
    have scannedShape := sourceRebuildScan_intervalPayloadNonnegative preparedNonnegative preparedStorage preparedOwner preparedField preparedShape scan
    have scans := sourceRebuildScan_history preparedStorage scan
    have scannedStorage := maintainedHistory_projection preparedStorage scans
    have scannedOwner := maintainedHistory_existingOwner preparedStorage preparedOwner scans
    obtain ⟨currentAttributes,currentKeys,currentTyped⟩ := preparedStorage.core.fields.attributes
    have scanFrame := maintainedHistory_attributeFrame currentTyped scans
    have scannedField : readAttribute iterated.heap (.reference tree) "succ" = some (.reference children) :=
      by simpa only [readAttribute,scanFrame] using preparedField
    have scannedNonnegative : 0 ≤ nextTime := by
      rcases sourceRebuildScan_timeCases scan with same | increment <;> omega
    exact ih scannedNonnegative scannedStorage scannedOwner scannedField scannedShape

end LNF.Reducible.DfsD3
