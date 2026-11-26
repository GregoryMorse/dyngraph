module

public import LNF.Reducible.SourceCallerConstructedParentStrict

public section

/-! Entry-time injectivity is propagated through actual native clock writes.
The fresh timestamp is strictly above every previous entry. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SourceIntervalPreInjective (heap : Heap) (intervals : Nat) : Prop :=
  ∀ a b start, SourceIntervalEntryAt heap intervals a start →
    SourceIntervalEntryAt heap intervals b start → a = b

theorem sourceIntervalEntryAt_below {heap : Heap} {intervals : Nat} {node start ceiling : Int}
    (shape : SourceIntervalPayloadBelowShape heap intervals ceiling)
    (entry : SourceIntervalEntryAt heap intervals node start) : start < ceiling := by
  obtain ⟨cell,post,read,array⟩ := entry
  obtain ⟨oldCell,oldStart,oldPost,reference,oldArray,bound,postBound⟩ := shape node _ read
  have cells : cell = oldCell := Value.reference.inj reference
  subst oldCell
  have same : start = oldStart :=
    Value.integer.inj (List.cons.inj (Object.array.inj (Option.some.inj (array.symm.trans oldArray)))).1
  simpa only [same] using bound

theorem sourceIntervalPreInjective_ofFrames {heap after : Heap} {intervals : Nat}
    (unique : SourceIntervalPreInjective heap intervals)
    (frame : ∀ node start, SourceIntervalEntryAt after intervals node start ↔ SourceIntervalEntryAt heap intervals node start) :
    SourceIntervalPreInjective after intervals := by
  intro a b start left right
  exact unique a b start ((frame a start).mp left) ((frame b start).mp right)

theorem sourceRebuildEnterClock_nodeEntryAt_iff {before after : OwnedHeap}
    {tree children intervals reverse graph visited : Nat} {node time start : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    SourceIntervalEntryAt after.heap intervals node start ↔ start = time := by
  obtain ⟨newCell,newRead,newArray⟩ := sourceRebuildEnterClock_intervalEntry storage run
  constructor
  · rintro ⟨cell,post,read,array⟩
    have cells : cell = newCell := Value.reference.inj (Option.some.inj (read.symm.trans newRead))
    subst newCell
    exact Value.integer.inj (List.cons.inj (Object.array.inj (Option.some.inj (array.symm.trans newArray)))).1
  · intro same
    subst start
    exact ⟨newCell,.none,newRead,newArray⟩

theorem sourceRebuildEnterClock_preInjective {before after : OwnedHeap}
    {tree children intervals reverse graph visited : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (unique : SourceIntervalPreInjective before.heap intervals)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    SourceIntervalPreInjective after.heap intervals := by
  intro a b start left right
  by_cases leftNew : a = node
  · subst a
    have startSame := (sourceRebuildEnterClock_nodeEntryAt_iff storage run).mp left
    by_cases rightNew : b = node
    · exact rightNew.symm
    · have previous := (sourceRebuildEnterClock_otherEntryAt_iff storage shape rightNew run).mp right
      have below := sourceIntervalEntryAt_below shape previous
      omega
  · by_cases rightNew : b = node
    · subst b
      have startSame := (sourceRebuildEnterClock_nodeEntryAt_iff storage run).mp right
      have previous := (sourceRebuildEnterClock_otherEntryAt_iff storage shape leftNew run).mp left
      have below := sourceIntervalEntryAt_below shape previous
      omega
    · exact unique a b start
        ((sourceRebuildEnterClock_otherEntryAt_iff storage shape leftNew run).mp left)
        ((sourceRebuildEnterClock_otherEntryAt_iff storage shape rightNew run).mp right)

theorem sourceRebuildAllocation_entryAt_iff {before after : OwnedHeap}
    {tree children intervals reverse graph allocated : Nat} {role : StorageRole} {object : Object}
    {candidate start : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : allocateOwned before allocated role object = some after) :
    SourceIntervalEntryAt after.heap intervals candidate start ↔ SourceIntervalEntryAt before.heap intervals candidate start := by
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

theorem sourceRebuildPrepare_preInjective {before after : OwnedHeap}
    {tree children intervals reverse graph allsources visited : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre prepared : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (unique : SourceIntervalPreInjective before.heap intervals)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre
      before prepared nextTime after) : SourceIntervalPreInjective after.heap intervals := by
  cases run with
  | fresh pending clock iterator =>
    have currentUnique := sourceRebuildEnterClock_preInjective storage shape unique clock
    have current := maintainedHistory_projection storage (sourceRebuildEnterClock_history storage clock)
    cases iterator with
    | native mode source allocate =>
      exact sourceIntervalPreInjective_ofFrames currentUnique (fun _ _ => sourceRebuildAllocation_entryAt_iff current allocate)
    | sorted mode source keys enumeration allocate =>
      exact sourceIntervalPreInjective_ofFrames currentUnique (fun _ _ => sourceRebuildAllocation_entryAt_iff current allocate)
  | resume initialized => exact unique

end LNF.Reducible.DfsD3
