module

import LNF.Reducible.SourceRebuildParentEntryFrames
public import LNF.Reducible.SourceRebuildVisitedIntervalDomain

public section

/-! Converse interval/visited key invariant, derived through actual stores
and loops. It discharges fresh-child interval absence from the source guard. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SourceRebuildIntervalVisitedKeys (heap : Heap) (intervals visited : Nat) : Prop :=
  ∀ node value, readSubscript heap (.reference intervals) (.integer node) = some value →
    nativeIntSetContains heap (.reference visited) node = some true

private theorem keys_frame {before after : Heap} {intervals visited : Nat}
    (domain : SourceRebuildIntervalVisitedKeys before intervals visited)
    (dictionary : after intervals = before intervals) (set : after visited = before visited) :
    SourceRebuildIntervalVisitedKeys after intervals visited := by
  intro node value read
  have previous : readSubscript before (.reference intervals) (.integer node) = some value :=
    by simpa only [readSubscript,dictionary] using read
  simpa only [nativeIntSetContains,set] using domain node value previous

theorem sourceRebuildEnterClock_intervalVisitedKeys {before after : OwnedHeap}
    {tree children intervals reverse graph visited : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildIntervalVisitedKeys before.heap intervals visited)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    SourceRebuildIntervalVisitedKeys after.heap intervals visited := by
  obtain ⟨previous,current,previousTyped,currentTyped,membership⟩ := sourceRebuildEnterClock_visitedMembership run
  intro candidate value read
  have belongs : .integer candidate ∈ current := by
    by_cases same : candidate = node
    · subst candidate
      exact (membership _).mpr (Or.inl rfl)
    · have frame := sourceRebuildEnterClock_otherIntervalRead storage same run
      have old := domain candidate value (frame.symm.trans read)
      have oldMember : .integer candidate ∈ previous := by
        simpa [nativeIntSetContains,previousTyped] using old
      exact (membership _).mpr (Or.inr oldMember)
  simpa [nativeIntSetContains,currentTyped] using belongs

theorem sourceRebuildPrepare_intervalVisitedKeys {before after : OwnedHeap}
    {tree children intervals reverse graph allsources visited : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre prepared : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildIntervalVisitedKeys before.heap intervals visited)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre
      before prepared nextTime after) : SourceRebuildIntervalVisitedKeys after.heap intervals visited := by
  cases run with
  | @fresh entered after prepared pending clock iterator =>
    have enteredDomain := sourceRebuildEnterClock_intervalVisitedKeys storage domain clock
    have current := maintainedHistory_projection storage (sourceRebuildEnterClock_history storage clock)
    obtain ⟨timestamp⟩ := current.core.clock
    have same : intervals = timestamp.intervalAddress := Value.reference.inj timestamp.intervalReference
    have typed := timestamp.intervalHeap
    rw [← same] at typed
    have dictionaryFrame : after.heap intervals = entered.heap intervals := by
      cases iterator with
      | native mode source allocate => exact allocateOwned_existingObjects allocate _ _ typed
      | sorted mode source keys enumeration allocate => exact allocateOwned_existingObjects allocate _ _ typed
    intro candidate value read
    have setFrame : ∀ values, entered.heap visited = some (.set values) → after.heap visited = entered.heap visited := by
      intro values visitedTyped
      cases iterator with
      | native mode source allocate => exact allocateOwned_existingObjects allocate _ _ visitedTyped
      | sorted mode source keys enumeration allocate => exact allocateOwned_existingObjects allocate _ _ visitedTyped
    obtain ⟨previous,values,beforeTyped,visitedTyped,membership⟩ := sourceRebuildEnterClock_visitedMembership clock
    exact keys_frame enteredDomain dictionaryFrame (setFrame values visitedTyped) candidate value read
  | resume initialized => exact domain

theorem sourceRebuildWhile_intervalVisitedKeys {before after : OwnedHeap}
    {tree children intervals reverse graph allsources stack visited : Nat} {order : Option Nat}
    {time finalTime : Int} {previous : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap visited = some (.set previous))
    (domain : SourceRebuildIntervalVisitedKeys before.heap intervals visited)
    (run : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited order
      time before finalTime after) : SourceRebuildIntervalVisitedKeys after.heap intervals visited := by
  induction run generalizing previous with
  | done => exact domain
  | step length nonzero pop nodeRead preRead prepare scan tail ih =>
    have mutation := rebuildArrayPop_mutation pop
    have poppedStorage := maintainedStorage_array storage mutation
    obtain ⟨clock⟩ := storage.core.clock
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have intervalTyped := clock.intervalHeap
    rw [← same] at intervalTyped
    have dictionaryFrame := arrayMutation_dictionary _ _ mutation _ _ _ intervalTyped
    have setFrame := arrayMutation_setObjectFrame mutation visited previous typed
    have poppedDomain := keys_frame domain dictionaryFrame setFrame
    have preparedDomain := sourceRebuildPrepare_intervalVisitedKeys poppedStorage poppedDomain prepare
    have preparedStorage := maintainedHistory_projection poppedStorage (sourceRebuildPrepare_history poppedStorage prepare)
    obtain ⟨current,currentTyped,membership,clockTime⟩ := sourceRebuildPrepare_visitedMembership (setFrame.trans typed) prepare
    have scannedDomain := keys_frame preparedDomain
      (sourceRebuildScan_intervalDictionaryFrame preparedStorage scan)
      (sourceRebuildScan_visitedFrame scan visited current currentTyped)
    have scannedStorage := maintainedHistory_projection preparedStorage (sourceRebuildScan_history preparedStorage scan)
    exact ih scannedStorage ((sourceRebuildScan_visitedFrame scan visited current currentTyped).trans currentTyped) scannedDomain

theorem sourceBackendSeed_intervalVisitedKeys {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool} {intervals reverse visited : Nat}
    (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    SourceRebuildIntervalVisitedKeys after.heap intervals visited := by
  cases run with
  | seed tree clock =>
    cases clock with
    | dictionaries interval rev =>
      have empty := (allocateOwned_new_role interval).2
      have frame := allocateOwned_existingObjects rev _ _ empty
      intro node value read
      simp [readSubscript,frame,empty] at read

theorem sourceRebuildFreshGuard_intervalAbsent {heap : Heap} {intervals visited : Nat} {node : Int}
    (keys : SourceRebuildIntervalVisitedKeys heap intervals visited)
    (guard : nativeIntSetContains heap (.reference visited) node = some false) :
    readSubscript heap (.reference intervals) (.integer node) = none := by
  cases read : readSubscript heap (.reference intervals) (.integer node) with
  | none => rfl
  | some value =>
    have impossible := (keys node value read).symm.trans guard
    cases impossible

theorem sourceRebuildScan_intervalVisitedKeys {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited : Nat} {order : Option Nat}
    {node time finalTime : Int} {pre : Value} {index : Nat} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap visited = some (.set values))
    (keys : SourceRebuildIntervalVisitedKeys before.heap intervals visited)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited order
      node time pre index before finalTime after) : SourceRebuildIntervalVisitedKeys after.heap intervals visited := by
  exact keys_frame keys (sourceRebuildScan_intervalDictionaryFrame storage run)
    (sourceRebuildScan_visitedFrame run visited values typed)

theorem sourceWholeRebuild_intervalVisitedKeys {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    {order : Option Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse order before after) :
    SourceRebuildIntervalVisitedKeys after.heap intervals visited := by
  cases run with
  | @rebuild controls constructed looped after finalTime returnedTuple setup seed loop returnTuple =>
    have storage := sourceRebuildSetupSeed_maintained live registry setup seed
    have empty := sourceRebuildSetupSeed_emptyVisited live setup seed
    have keys := sourceRebuildWhile_intervalVisitedKeys storage empty (sourceBackendSeed_intervalVisitedKeys seed) loop
    have current := sourceRebuildWhile_maintained storage loop
    obtain ⟨values,visitedTyped,monotone⟩ := sourceRebuildWhile_visitedMonotone empty loop
    have visitedFrame := allocateOwned_existingObjects returnTuple _ _ visitedTyped
    obtain ⟨clock⟩ := current.core.clock
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have typed := clock.intervalHeap
    rw [← same] at typed
    exact keys_frame keys (allocateOwned_existingObjects returnTuple _ _ typed) visitedFrame

theorem sourceRebuildNext_intervalVisitedKeys {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph visited index : Nat} {order : Option Nat}
    {pre : Value} {result : Option Int} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap visited = some (.set values))
    (keys : SourceRebuildIntervalVisitedKeys before.heap intervals visited)
    (run : SourceRebuildNextRun order pre index before.heap result after) :
    SourceRebuildIntervalVisitedKeys after intervals visited := by
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    obtain ⟨clock⟩ := storage.core.clock
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have intervalTyped := clock.intervalHeap
    rw [← same] at intervalTyped
    have mutation := arraySet_mutation advance
    exact keys_frame keys (arrayMutation_dictionary _ _ mutation _ _ _ intervalTyped)
      (arrayMutation_setObjectFrame mutation visited values typed)
  | nativeDone => exact keys
  | sortedYield => exact keys
  | sortedDone => exact keys

end LNF.Reducible.DfsD3
