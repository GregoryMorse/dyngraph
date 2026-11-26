module

import LNF.Reducible.SourceRebuildPendingRowsIdentity
public import LNF.Reducible.SourceRebuildPendingPosts
import LNF.Reducible.SourceRebuildPostInjective

public section

/-! Forward unfinished-payload conservation under actual source writes.
    None exit slots are preserved in suspended rows; the active row closes. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem unfinished_frame {heap after : Heap} {intervals : Nat} {node : Int}
    (dictionaryFrame : after intervals = heap intervals)
    (cellFrame : ∀ node cell, readSubscript heap (.reference intervals) (.integer node) =
      some (.reference cell) → after cell = heap cell) :
    SourceRebuildUnfinishedPost after intervals node ↔ SourceRebuildUnfinishedPost heap intervals node := by
  constructor
  · rintro ⟨cell,start,read,array⟩
    have previous : readSubscript heap (.reference intervals) (.integer node) = some (.reference cell) :=
      by simpa only [readSubscript,dictionaryFrame] using read
    exact ⟨cell,start,previous,by simpa only [cellFrame node cell previous] using array⟩
  · rintro ⟨cell,start,read,array⟩
    exact ⟨cell,start,by simpa only [readSubscript,dictionaryFrame] using read,(cellFrame node cell read).trans array⟩

theorem sourceRebuildNext_unfinishedPost_iff {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph index : Nat} {order : Option Nat}
    {pre : Value} {result : Option Int} {candidate : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : order = none → ∀ address, pre = .reference address → before.owners address = some (.privateStorage 11))
    (run : SourceRebuildNextRun order pre index before.heap result after) :
    SourceRebuildUnfinishedPost after intervals candidate ↔ SourceRebuildUnfinishedPost before.heap intervals candidate := by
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
    apply unfinished_frame dictionaryFrame
    intro node cell read
    obtain ⟨address,reference,cellOwned⟩ := clock.cellsOwned node _ read
    have equal : cell = address := Value.reference.inj reference
    subst address
    have different := storage_roles_separate before.owners cell cursor
      (.intervalList node) (.privateStorage 11) cellOwned (owned mode cursor rfl) (by intro equal; cases equal)
    cases cursorTyped : before.heap cursor <;> simp [cursorTyped] at advance
    rename_i object
    cases object <;> try simp at advance
    rw [arraySet_result cursorTyped actual]
    exact replaceObject_other _ _ _ _ different
  | nativeDone => rfl
  | sortedYield => rfl
  | sortedDone => rfl

theorem sourceRebuildPop_unfinishedPost_iff {before : OwnedHeap} {after : Heap} {value : Value}
    {tree children intervals reverse graph stack : Nat} {candidate : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (run : arrayPopLast before.heap (.reference stack) = some (value,after)) :
    SourceRebuildUnfinishedPost after intervals candidate ↔ SourceRebuildUnfinishedPost before.heap intervals candidate := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  have typed := clock.intervalHeap
  rw [← same] at typed
  apply unfinished_frame (arrayMutation_dictionary _ _ (rebuildArrayPop_mutation run) _ _ _ typed)
  intro node cell read
  obtain ⟨address,reference,cellOwned⟩ := clock.cellsOwned node _ read
  have equal : cell = address := Value.reference.inj reference
  subst address
  have different := storage_roles_separate before.owners cell stack (.intervalList node)
    privateStackRole cellOwned stackOwned (by simp [privateStackRole])
  exact callerArrayPop_addressFrame different run

theorem sourceRebuildAllocation_unfinishedPost_iff {before after : OwnedHeap}
    {tree children intervals reverse graph allocated : Nat} {role : StorageRole} {object : Object}
    {candidate : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : allocateOwned before allocated role object = some after) :
    SourceRebuildUnfinishedPost after.heap intervals candidate ↔ SourceRebuildUnfinishedPost before.heap intervals candidate := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  have typed := clock.intervalHeap
  rw [← same] at typed
  have dictionaryFrame := allocateOwned_existingObjects run _ _ typed
  have cellFrame : ∀ node cell,
      readSubscript before.heap (.reference intervals) (.integer node) = some (.reference cell) →
      after.heap cell = before.heap cell := by
    intro node cell read
    obtain ⟨address,reference,owned⟩ := clock.cellsOwned node _ read
    have equal : cell = address := Value.reference.inj reference
    subst address
    obtain ⟨existing,typed⟩ := storage.core.live _ _ owned
    exact allocateOwned_existingObjects run _ _ typed
  constructor
  · rintro ⟨cell,post,read,array⟩
    have previous : readSubscript before.heap (.reference intervals) (.integer candidate) = some (.reference cell) :=
      by simpa only [readSubscript,dictionaryFrame] using read
    exact ⟨cell,post,previous,by simpa only [cellFrame candidate cell previous] using array⟩
  · rintro ⟨cell,post,read,array⟩
    exact ⟨cell,post,by simpa only [readSubscript,dictionaryFrame] using read,(cellFrame candidate cell read).trans array⟩


theorem sourceRebuildEnterClock_otherUnfinishedPost {before after : OwnedHeap}
    {tree children intervals reverse graph visited : Nat} {node candidate time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (different : candidate ≠ node)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after)
    (unfinished : SourceRebuildUnfinishedPost before.heap intervals candidate) :
    SourceRebuildUnfinishedPost after.heap intervals candidate := by
  obtain ⟨cell,start,read,array⟩ := unfinished
  exact ⟨cell,start,(sourceRebuildEnterClock_otherIntervalRead storage different run).trans read,
    sourceRebuildEnterClock_arrayContents array run⟩

theorem sourceRebuildDescend_preservesUnfinishedPost {before after : OwnedHeap}
    {tree children intervals reverse graph stack : Nat} {parent child candidate : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceRebuildDescendRun tree children stack parent child pre before after)
    (unfinished : SourceRebuildUnfinishedPost before.heap intervals candidate) :
    SourceRebuildUnfinishedPost after.heap intervals candidate := by
  obtain ⟨cell,start,read,array⟩ := unfinished
  obtain ⟨clock⟩ := storage.core.clock
  obtain ⟨address,reference,owned⟩ := clock.cellsOwned candidate _ read
  have same : address = cell := Value.reference.inj reference.symm
  subst address
  exact ⟨cell,start,by simpa only [readSubscript,sourceRebuildDescend_intervalDictionaryFrame storage run] using read,
    (sourceRebuildDescend_existingIntervalPayloadFrame storage stackOwned owned array childField run).2⟩

theorem sourceRebuildExitClock_preservesOtherUnfinishedPost {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {node candidate time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (different : candidate ≠ node)
    (run : SourceRebuildExitClockRun intervals reverse node time before after)
    (unfinished : SourceRebuildUnfinishedPost before.heap intervals candidate) :
    SourceRebuildUnfinishedPost after.heap intervals candidate := by
  obtain ⟨cell,start,read,array⟩ := unfinished
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  cases run with
  | exit lookup slot reverseWrite =>
    have dictionaryFrame := timestampHeapRun_interval_frame clock (.write lookup slot reverseWrite)
    rw [← same] at dictionaryFrame
    obtain ⟨address,reference,owned⟩ := clock.cellsOwned candidate _ read
    have equal : address = cell := Value.reference.inj reference.symm
    subst address
    obtain ⟨target,targetReference,targetOwned⟩ := clock.cellsOwned node _ lookup
    rw [targetReference] at slot
    have actual := slot
    cases targetTyped : before.heap target <;> simp [arraySet,targetTyped] at slot
    rename_i object
    cases object <;> try simp at slot
    have first := arraySet_roleFrame targetTyped targetOwned actual cell (.intervalList candidate) owned (by simpa using different)
    have slotted := first.trans array
    exact ⟨cell,start,by simpa only [readSubscript,dictionaryFrame] using read,
      (dictionaryWrite_array_frame slotted reverseWrite).trans slotted⟩

@[expose] def SourceRebuildPendingOpenRows (heap : Heap) (intervals : Nat) (rows : List RebuildPendingRow) : Prop :=
  ∀ row ∈ rows, row.2.2 ≠ .none → SourceRebuildUnfinishedPost heap intervals row.2.1

theorem sourceRebuildPendingOpenRows_enter {before after : OwnedHeap}
    {tree children intervals reverse graph visited : Nat} {node time : Int} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (openRows : SourceRebuildPendingOpenRows before.heap intervals rows)
    (activeAbsent : node ∉ rows.map (fun row => row.2.1))
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    SourceRebuildPendingOpenRows after.heap intervals rows ∧ SourceRebuildUnfinishedPost after.heap intervals node := by
  refine ⟨?_,?_⟩
  · intro row member initialized
    have different : row.2.1 ≠ node := by
      intro equal
      exact activeAbsent (List.mem_map.mpr ⟨row,member,equal⟩)
    exact sourceRebuildEnterClock_otherUnfinishedPost storage different run (openRows row member initialized)
  · obtain ⟨cell,read,array⟩ := sourceRebuildEnterClock_intervalEntry storage run
    exact ⟨cell,time,read,array⟩

theorem sourceRebuildPendingOpenRows_prepare {before after : OwnedHeap}
    {tree children intervals reverse graph allsources visited : Nat} {node time nextTime : Int}
    {pre prepared : Value} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (openRows : SourceRebuildPendingOpenRows before.heap intervals rows)
    (activeAbsent : node ∉ rows.map (fun row => row.2.1))
    (activeOpen : pre ≠ .none → SourceRebuildUnfinishedPost before.heap intervals node)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
      before prepared nextTime after) :
    SourceRebuildPendingOpenRows after.heap intervals rows ∧ SourceRebuildUnfinishedPost after.heap intervals node := by
  cases run with
  | fresh pending clock iterator =>
    obtain ⟨currentRows,currentOpen⟩ := sourceRebuildPendingOpenRows_enter storage openRows activeAbsent clock
    have current := maintainedHistory_projection storage (sourceRebuildEnterClock_history storage clock)
    cases iterator with
    | native mode source allocate =>
      exact ⟨fun row member ready => (sourceRebuildAllocation_unfinishedPost_iff current allocate).mpr
        (currentRows row member ready), (sourceRebuildAllocation_unfinishedPost_iff current allocate).mpr currentOpen⟩
    | sorted mode => cases mode
  | resume ready => exact ⟨openRows,activeOpen ready⟩

end LNF.Reducible.DfsD3
