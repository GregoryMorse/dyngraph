module

public import LNF.Reducible.SourceRebuildPendingPosts
import LNF.Reducible.SourceRebuildIntervalPayloadLoop

public section

/-! Actual entry/pop/scan/while conservation and executed stack completion.
    Integer exits here do not assert semantic DFS clock correspondence. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem unfinished_arrayFrame {heap after : Heap} {intervals : Nat} {candidate : Int}
    (shape : SourceIntervalPayloadShape heap intervals)
    (dictionaryFrame : after intervals = heap intervals)
    (arrayFrame : ∀ address values, heap address = some (.array values) → after address = heap address)
    (unfinished : SourceRebuildUnfinishedPost after intervals candidate) :
    SourceRebuildUnfinishedPost heap intervals candidate := by
  obtain ⟨cell,start,read,typed⟩ := unfinished
  have previous : readSubscript heap (.reference intervals) (.integer candidate) = some (.reference cell) :=
    by simpa only [readSubscript,dictionaryFrame] using read
  obtain ⟨address,entry,post,reference,array⟩ := shape candidate _ previous
  have equal : cell = address := Value.reference.inj reference
  subst address
  exact ⟨cell,start,previous,(arrayFrame _ _ array).symm.trans typed⟩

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

private theorem store_unfinishedOther {before after : OwnedHeap} {intervals cell : Nat}
    {node candidate time : Int} {entries : Int → Option Value} {keys : List Int}
    (typed : before.heap intervals = some (.dictionary entries keys))
    (shape : SourceIntervalPayloadShape before.heap intervals)
    (different : candidate ≠ node)
    (run : OwnedArrayStoreRun before (.reference intervals) node cell (.intervalList node)
      [.integer time,.none] after)
    (unfinished : SourceRebuildUnfinishedPost after.heap intervals candidate) :
    SourceRebuildUnfinishedPost before.heap intervals candidate := by
  cases run with
  | store allocate assign =>
    have dictionaryFrame := allocateOwned_existingObjects allocate _ _ typed
    obtain ⟨address,start,read,array⟩ := unfinished
    have assignFrame := dictionaryWrite_otherKey different assign
    have previous : readSubscript before.heap (.reference intervals) (.integer candidate) = some (.reference address) := by
      have allocatedRead := assignFrame.symm.trans read
      simpa only [readSubscript,dictionaryFrame] using allocatedRead
    obtain ⟨target,entry,post,reference,beforeArray⟩ := shape candidate _ previous
    have equal : address = target := Value.reference.inj reference
    subst target
    have allocatedArray := (allocateOwned_existingObjects allocate _ _ beforeArray).trans beforeArray
    have first := allocateOwned_existingObjects allocate _ _ beforeArray
    have second := dictionaryWrite_array_frame allocatedArray assign
    exact ⟨address,start,previous,(second.trans first).symm.trans array⟩

theorem sourceRebuildEnterClock_unfinishedOther {before after : OwnedHeap}
    {tree children intervals reverse graph visited : Nat} {node candidate time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadShape before.heap intervals)
    (different : candidate ≠ node)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after)
    (unfinished : SourceRebuildUnfinishedPost after.heap intervals candidate) :
    SourceRebuildUnfinishedPost before.heap intervals candidate := by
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
    have visitedStorage := maintainedHistory_projection storage (rebuildVisitedInsert_history visit)
    have visitedShape : SourceIntervalPayloadShape visitedHeap intervals := by
      intro label value read
      have previous : readSubscript before.heap (.reference intervals) (.integer label) = some value :=
        by simpa only [readSubscript,dictionaryFrame] using read
      obtain ⟨address,entry,post,reference,array⟩ := shape label value previous
      exact ⟨address,entry,post,reference,(arrayFrame _ _ array).trans array⟩
    have intervalStorage := maintainedStorage_intervalStore visitedStorage interval
    obtain ⟨currentClock⟩ := intervalStorage.core.clock
    have currentIntervals : intervals = currentClock.intervalAddress := Value.reference.inj currentClock.intervalReference
    have currentReverse : reverse = currentClock.reverseAddress := Value.reference.inj currentClock.reverseReference
    have write := reverseWrite
    rw [currentReverse] at write
    have lastFrame := dictionaryWrite_other_owner_frame currentClock.reverseOwned currentClock.intervalOwned (by decide) write
    rw [← currentIntervals] at lastFrame
    obtain ⟨address,start,read,array⟩ := unfinished
    have intervalRead : readSubscript intervalled.heap (.reference intervals) (.integer candidate) = some (.reference address) :=
      by simpa only [readSubscript,lastFrame] using read
    have priorArray : intervalled.heap address = some (.array [.integer start,.none]) := by
      have actual := reverseWrite
      cases reverseTyped : intervalled.heap reverse <;> simp [dictionaryWrite,reverseTyped] at actual
      rename_i object
      cases object <;> try simp at actual
      have separate : address ≠ reverse := by
        obtain ⟨ownedAddress,reference,owned⟩ := currentClock.cellsOwned candidate _ intervalRead
        have equal : ownedAddress = address := Value.reference.inj reference.symm
        subst ownedAddress
        exact storage_roles_separate intervalled.owners address reverse (.intervalList candidate)
          .reverseDictionary owned (by simpa only [currentReverse] using currentClock.reverseOwned) (by simp)
      cases actual
      simpa only [replaceObject_other _ _ _ _ separate] using array
    have prior := store_unfinishedOther (dictionaryFrame.trans typed) visitedShape different interval
      ⟨address,start,intervalRead,priorArray⟩
    exact unfinished_arrayFrame shape dictionaryFrame arrayFrame prior

theorem sourceRebuildPrepare_pendingPostConservation {before after : OwnedHeap}
    {tree children intervals reverse graph allsources visited : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre prepared : Value} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadShape before.heap intervals)
    (coverage : ∀ candidate, SourceRebuildUnfinishedPost before.heap intervals candidate →
      candidate = node ∨ ∃ row ∈ rows, row.2.1 = candidate)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre
      before prepared nextTime after) :
    ∀ candidate, SourceRebuildUnfinishedPost after.heap intervals candidate →
      candidate = node ∨ ∃ row ∈ rows, row.2.1 = candidate := by
  cases run with
  | @fresh entered finalState preparedValue pending clock iterator =>
    have enteredShape := sourceRebuildEnterClock_intervalPayloadShape storage shape clock
    have enteredStorage := maintainedHistory_projection storage (sourceRebuildEnterClock_history storage clock)
    obtain ⟨timestamp⟩ := enteredStorage.core.clock
    have same : intervals = timestamp.intervalAddress := Value.reference.inj timestamp.intervalReference
    have typed := timestamp.intervalHeap
    rw [← same] at typed
    intro candidate unfinished
    by_cases equal : candidate = node
    · exact Or.inl equal
    · have prior : SourceRebuildUnfinishedPost entered.heap intervals candidate := by
        cases iterator with
        | native mode source allocate =>
          exact unfinished_arrayFrame enteredShape (allocateOwned_existingObjects allocate _ _ typed)
            (fun _ _ array => allocateOwned_existingObjects allocate _ _ array) unfinished
        | sorted mode source keys enumeration allocate =>
          exact unfinished_arrayFrame enteredShape (allocateOwned_existingObjects allocate _ _ typed)
            (fun _ _ array => allocateOwned_existingObjects allocate _ _ array) unfinished
      exact coverage candidate (sourceRebuildEnterClock_unfinishedOther storage shape equal clock prior)
  | resume initialized => exact coverage

theorem sourceRebuildPop_unfinishedPost {before : OwnedHeap} {after : Heap} {value : Value}
    {tree children intervals reverse graph stack : Nat} {candidate : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (run : arrayPopLast before.heap (.reference stack) = some (value,after))
    (unfinished : SourceRebuildUnfinishedPost after intervals candidate) :
    SourceRebuildUnfinishedPost before.heap intervals candidate := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  have typed := clock.intervalHeap
  rw [← same] at typed
  have dictionaryFrame := arrayMutation_dictionary _ _ (rebuildArrayPop_mutation run) _ _ _ typed
  obtain ⟨cell,start,read,array⟩ := unfinished
  have previous : readSubscript before.heap (.reference intervals) (.integer candidate) = some (.reference cell) :=
    by simpa only [readSubscript,dictionaryFrame] using read
  obtain ⟨address,reference,owned⟩ := clock.cellsOwned candidate _ previous
  have equal : address = cell := Value.reference.inj reference.symm
  subst address
  have different := storage_roles_separate before.owners cell stack (.intervalList candidate)
    privateStackRole owned stackOwned (by simp [privateStackRole])
  exact ⟨cell,start,previous,(callerArrayPop_addressFrame different run).symm.trans array⟩

theorem sourceRebuildPop_intervalPayloadShape {before : OwnedHeap} {after : Heap} {value : Value}
    {tree children intervals reverse graph stack : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (shape : SourceIntervalPayloadShape before.heap intervals)
    (run : arrayPopLast before.heap (.reference stack) = some (value,after)) : SourceIntervalPayloadShape after intervals := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  have typed := clock.intervalHeap
  rw [← same] at typed
  have dictionaryFrame := arrayMutation_dictionary _ _ (rebuildArrayPop_mutation run) _ _ _ typed
  intro candidate cell read
  have previous : readSubscript before.heap (.reference intervals) (.integer candidate) = some cell :=
    by simpa only [readSubscript,dictionaryFrame] using read
  obtain ⟨address,start,post,reference,array⟩ := shape candidate cell previous
  obtain ⟨ownedAddress,ownedReference,owned⟩ := clock.cellsOwned candidate cell previous
  have equal : ownedAddress = address := Value.reference.inj (ownedReference.symm.trans reference)
  subst ownedAddress
  have different := storage_roles_separate before.owners address stack (.intervalList candidate)
    privateStackRole owned stackOwned (by simp [privateStackRole])
  exact ⟨address,start,post,reference,(callerArrayPop_addressFrame different run).trans array⟩

theorem sourceRebuildWhile_completedPosts {before after : OwnedHeap}
    {tree children intervals reverse graph allsources stack visited : Nat}
    {time finalTime : Int} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (pending : SourceRebuildPendingStack before stack rows)
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (shape : SourceIntervalPayloadShape before.heap intervals)
    (coverage : SourceRebuildPendingPostCoverage before.heap intervals rows)
    (run : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none
      time before finalTime after) :
    ∀ candidate, ¬ SourceRebuildUnfinishedPost after.heap intervals candidate := by
  induction run generalizing rows with
  | done guard =>
    have length : rows.length = 0 := by simpa [sourceArrayLength,pending.contents] using guard
    have empty : rows = [] := by
      cases rows with
      | nil => rfl
      | cons head tail => simp at length
    intro candidate unfinished
    obtain ⟨row,member,_⟩ := coverage candidate unfinished
    simp [empty] at member
  | @step before prepared iterated after popped tuple pre nextPre size node time preparedTime nextTime finalTime
      length nonzero pop nodeRead preRead prepare scan tail ih =>
    obtain ⟨priorRows,address,decomposition,valueEqual,poppedPending,poppedCursor⟩ :=
      sourceRebuildPendingStack_pop pending pop nodeRead preRead
    have mutation := rebuildArrayPop_mutation pop
    have poppedStorage := maintainedStorage_array storage mutation
    have poppedShape := sourceRebuildPop_intervalPayloadShape storage pending.owned shape pop
    have poppedCoverage : ∀ candidate, SourceRebuildUnfinishedPost popped intervals candidate →
        candidate = node ∨ ∃ row ∈ priorRows, row.2.1 = candidate := by
      intro candidate unfinished
      obtain ⟨row,member,equal⟩ := coverage candidate (sourceRebuildPop_unfinishedPost storage pending.owned pop unfinished)
      rw [decomposition] at member
      rcases List.mem_append.mp member with old | active
      · exact Or.inr ⟨row,old,equal⟩
      · have same : row = (address,node,pre) := by simpa using active
        subst row
        exact Or.inl equal.symm
    have prepareHistory := sourceRebuildPrepare_history poppedStorage prepare
    have preparedStorage := maintainedHistory_projection poppedStorage prepareHistory
    have preparedPending := sourceRebuildPendingStack_prepare poppedPending prepare
    have preparedShape := sourceRebuildPrepare_intervalPayloadShape poppedStorage poppedShape prepare
    have preparedCoverage := sourceRebuildPrepare_pendingPostConservation poppedStorage poppedShape poppedCoverage prepare
    obtain ⟨cursor,receiver,index,equal,cursorOwned,cursorTyped⟩ := sourceRebuildPendingCursor_prepare poppedCursor prepare
    subst nextPre
    have poppedField : readAttribute popped (.reference tree) "succ" = some (.reference children) :=
      (arrayMutation_attribute_read _ _ mutation _ _).trans childField
    obtain ⟨attributes,keys,typed⟩ := poppedStorage.core.fields.attributes
    have prepareFrame := maintainedHistory_attributeFrame typed prepareHistory
    have preparedField : readAttribute prepared.heap (.reference tree) "succ" = some (.reference children) :=
      by simpa only [readAttribute,prepareFrame] using poppedField
    obtain ⟨iteratedRows,iteratedPending,iteratedCoverage⟩ := sourceRebuildScan_pendingPostConservation
      preparedStorage preparedPending cursorOwned cursorTyped preparedField preparedShape preparedCoverage scan
    have scannedShape := sourceRebuildScan_intervalPayloadShape preparedStorage preparedPending.owned preparedField preparedShape scan
    have scanHistory := sourceRebuildScan_history preparedStorage scan
    have iteratedStorage := maintainedHistory_projection preparedStorage scanHistory
    obtain ⟨currentAttributes,currentKeys,currentTyped⟩ := preparedStorage.core.fields.attributes
    have scanFrame := maintainedHistory_attributeFrame currentTyped scanHistory
    have iteratedField : readAttribute iterated.heap (.reference tree) "succ" = some (.reference children) :=
      by simpa only [readAttribute,scanFrame] using preparedField
    exact ih iteratedStorage iteratedPending iteratedField scannedShape iteratedCoverage

end LNF.Reducible.DfsD3
