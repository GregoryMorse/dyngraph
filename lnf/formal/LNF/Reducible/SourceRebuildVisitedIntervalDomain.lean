module

public import LNF.Reducible.SourceRebuildIntervalDictionaryFrames
import LNF.Reducible.SourceDeletionSetFrames
import LNF.Reducible.SourceRebuildVisitedEvolution

public section

/-! Executed entry stores establish interval keys for visited labels. Actual
preparation/scan/while preserve the domain. Entry exit slots are None: this
result deliberately leaves completed timestamp payloads as a separate clause. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SourceRebuildVisitedIntervalDomain (heap : Heap) (intervals visited : Nat) : Prop :=
  ∀ node, nativeIntSetContains heap (.reference visited) node = some true →
    ∃ value, readSubscript heap (.reference intervals) (.integer node) = some value

private theorem domain_frame {before after : Heap} {intervals visited : Nat}
    (domain : SourceRebuildVisitedIntervalDomain before intervals visited)
    (dictionary : after intervals = before intervals) (set : after visited = before visited) :
    SourceRebuildVisitedIntervalDomain after intervals visited := by
  intro node member
  have previous : nativeIntSetContains before (.reference visited) node = some true :=
    by simpa only [nativeIntSetContains,set] using member
  obtain ⟨value,read⟩ := domain node previous
  exact ⟨value,by simpa only [readSubscript,dictionary] using read⟩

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

private theorem enter_domain {before after : OwnedHeap}
    {tree children intervals reverse graph visited : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildVisitedIntervalDomain before.heap intervals visited)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    SourceRebuildVisitedIntervalDomain after.heap intervals visited := by
  cases run with
  | @enter visitedHeap afterHeap intervalled cell visit interval reverseWrite =>
    obtain ⟨oldClock⟩ := storage.core.clock
    have same : intervals = oldClock.intervalAddress := Value.reference.inj oldClock.intervalReference
    have typed : before.heap intervals = some (.dictionary oldClock.intervalEntries oldClock.intervalOrder) :=
      by simpa only [same] using oldClock.intervalHeap
    have visitFrame : visitedHeap intervals = before.heap intervals := by
      rcases rebuildVisitedInsert_primitive visit with equal | mutation
      · rw [equal]
      · cases mutation with
        | change setTyped =>
          exact replaceObject_other _ _ _ _ (by
            intro equal
            have incompatible := setTyped.symm.trans ((congrArg before.heap equal).symm.trans typed)
            cases incompatible)
    have visitedStorage := maintainedHistory_projection storage (rebuildVisitedInsert_history visit)
    have intervalStorage := maintainedStorage_intervalStore visitedStorage interval
    obtain ⟨clock⟩ := intervalStorage.core.clock
    have actualIntervals : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have actualReverse : reverse = clock.reverseAddress := Value.reference.inj clock.reverseReference
    have reverseFrame : afterHeap intervals = intervalled.heap intervals := by
      have write := reverseWrite
      rw [actualReverse] at write
      have frame := dictionaryWrite_other_owner_frame clock.reverseOwned clock.intervalOwned (by decide) write
      simpa only [actualIntervals] using frame
    have pointer := ownedArrayStore_pointer interval
    have oldReads : ∀ candidate, candidate ≠ node →
        readSubscript intervalled.heap (.reference intervals) (.integer candidate) =
          readSubscript before.heap (.reference intervals) (.integer candidate) := by
      intro candidate different
      cases interval with
      | store allocate assign =>
        have allocatedFrame := allocateOwned_existingObjects allocate _ _ (visitFrame.trans typed)
        have writeFrame := dictionaryWrite_otherKey different assign
        exact writeFrame.trans (by simp only [readSubscript,allocatedFrame,visitFrame])
    obtain ⟨previous,current,previousTyped,currentTyped,membership⟩ :=
      sourceRebuildEnterClock_visitedMembership (before := before) (.enter visit interval reverseWrite)
    dsimp only at previousTyped currentTyped
    intro candidate member
    have belongs : .integer candidate ∈ current := by
      simpa [nativeIntSetContains,currentTyped] using member
    rcases (membership _).mp belongs with entered | previousMember
    · have equal : candidate = node := Value.integer.inj entered
      subst candidate
      exact ⟨.reference cell,by simpa only [readSubscript,reverseFrame] using pointer⟩
    · by_cases equal : candidate = node
      · subst candidate
        exact ⟨.reference cell,by simpa only [readSubscript,reverseFrame] using pointer⟩
      · have oldMember : nativeIntSetContains before.heap (.reference visited) candidate = some true :=
          by simpa [nativeIntSetContains,previousTyped] using previousMember
        obtain ⟨value,read⟩ := domain candidate oldMember
        have frame : readSubscript afterHeap (.reference intervals) (.integer candidate) =
            readSubscript before.heap (.reference intervals) (.integer candidate) := by
          simpa only [readSubscript,reverseFrame] using oldReads candidate equal
        exact ⟨value,frame.trans read⟩

theorem sourceRebuildPrepare_visitedIntervalDomain {before after : OwnedHeap}
    {tree children intervals reverse graph allsources visited : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre prepared : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildVisitedIntervalDomain before.heap intervals visited)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre
      before prepared nextTime after) : SourceRebuildVisitedIntervalDomain after.heap intervals visited := by
  cases run with
  | @fresh entered after prepared pending clock iterator =>
    have enteredDomain := enter_domain storage domain clock
    have current := maintainedHistory_projection storage (sourceRebuildEnterClock_history storage clock)
    obtain ⟨timestamp⟩ := current.core.clock
    have same : intervals = timestamp.intervalAddress := Value.reference.inj timestamp.intervalReference
    have typed := timestamp.intervalHeap
    rw [← same] at typed
    have dictionaryFrame : after.heap intervals = entered.heap intervals := by
      cases iterator with
      | native mode source allocate => exact allocateOwned_existingObjects allocate _ _ typed
      | sorted mode source keys enumeration allocate => exact allocateOwned_existingObjects allocate _ _ typed
    intro candidate member
    have setFrame : ∀ values, entered.heap visited = some (.set values) → after.heap visited = entered.heap visited := by
      intro values visitedTyped
      cases iterator with
      | native mode source allocate => exact allocateOwned_existingObjects allocate _ _ visitedTyped
      | sorted mode source keys enumeration allocate => exact allocateOwned_existingObjects allocate _ _ visitedTyped
    obtain ⟨previous,values,beforeTyped,visitedTyped,membership⟩ := sourceRebuildEnterClock_visitedMembership clock
    exact domain_frame enteredDomain dictionaryFrame (setFrame values visitedTyped) candidate member
  | resume initialized => exact domain

theorem sourceRebuildWhile_visitedIntervalDomain {before after : OwnedHeap}
    {tree children intervals reverse graph allsources stack visited : Nat} {order : Option Nat}
    {time finalTime : Int} {previous : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap visited = some (.set previous))
    (domain : SourceRebuildVisitedIntervalDomain before.heap intervals visited)
    (run : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited order
      time before finalTime after) : SourceRebuildVisitedIntervalDomain after.heap intervals visited := by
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
    have poppedDomain := domain_frame domain dictionaryFrame setFrame
    have preparedDomain := sourceRebuildPrepare_visitedIntervalDomain poppedStorage poppedDomain prepare
    have preparedStorage := maintainedHistory_projection poppedStorage (sourceRebuildPrepare_history poppedStorage prepare)
    obtain ⟨current,currentTyped,membership,clockTime⟩ := sourceRebuildPrepare_visitedMembership (setFrame.trans typed) prepare
    have scannedDomain := domain_frame preparedDomain
      (sourceRebuildScan_intervalDictionaryFrame preparedStorage scan)
      (sourceRebuildScan_visitedFrame scan visited current currentTyped)
    have scannedStorage := maintainedHistory_projection preparedStorage (sourceRebuildScan_history preparedStorage scan)
    exact ih scannedStorage ((sourceRebuildScan_visitedFrame scan visited current currentTyped).trans currentTyped) scannedDomain

theorem sourceRebuildWhile_visitedIntervalReferences {before after : OwnedHeap}
    {tree children intervals reverse graph allsources stack visited : Nat} {order : Option Nat}
    {time finalTime : Int} {previous : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap visited = some (.set previous))
    (domain : SourceRebuildVisitedIntervalDomain before.heap intervals visited)
    (run : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited order
      time before finalTime after) : ∀ node,
      nativeIntSetContains after.heap (.reference visited) node = some true → ∃ cell,
        readSubscript after.heap (.reference intervals) (.integer node) = some (.reference cell) ∧
        after.owners cell = some (.intervalList node) := by
  have afterDomain := sourceRebuildWhile_visitedIntervalDomain storage typed domain run
  have current := sourceRebuildWhile_maintained storage run
  obtain ⟨clock⟩ := current.core.clock
  intro node visitedNode
  obtain ⟨value,read⟩ := afterDomain node visitedNode
  obtain ⟨cell,reference,owned⟩ := clock.cellsOwned node value read
  exact ⟨cell,by simpa only [reference] using read,owned⟩

end LNF.Reducible.DfsD3
