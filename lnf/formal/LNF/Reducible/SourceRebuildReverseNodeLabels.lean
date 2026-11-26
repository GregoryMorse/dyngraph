module

import LNF.Reducible.SourceRebuildReverseDictionaryFrame
public import LNF.Reducible.SourceDeletionIteratorDecoding

public section

/-! Actual reverse writes encode the current semantic node. Entry, exit,
    iterator and descent composition preserve the decoded reverse-value domain. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def SourceReverseNodeReadDomain (heap : Heap) (reverse : Nat) (label : N → Int) : Prop :=
  ∀ key value, readSubscript heap (.reference reverse) (.integer key) = some value →
    ∃ node, value = .integer (label node)

private theorem labels_frame {heap after : Heap} {reverse : Nat} {label : N → Int}
    (labels : SourceReverseNodeReadDomain heap reverse label) (frame : after reverse = heap reverse) :
    SourceReverseNodeReadDomain after reverse label := by
  intro key node read
  exact labels key node (by simpa only [readSubscript,frame] using read)

private theorem labels_write {heap after : Heap} {reverse : Nat} {label : N → Int} {key : Int} {node : N}
    (labels : SourceReverseNodeReadDomain heap reverse label)
    (run : dictionaryWrite heap (.reference reverse) key (.integer (label node)) = some after) :
    SourceReverseNodeReadDomain after reverse label := by
  cases typed : heap reverse <;> simp [dictionaryWrite,typed] at run
  rename_i object
  cases object <;> try simp at run
  cases run
  intro candidate value read
  by_cases same : candidate = key
  · subst candidate
    have equal : .integer (label node) = value := by simpa [readSubscript,replaceObject] using read
    exact ⟨node,equal.symm⟩
  · apply labels candidate value
    simpa [readSubscript,replaceObject,typed,same] using read

theorem sourceRebuildEnterClock_reverseNodeLabels {before after : OwnedHeap}
    {tree children intervals reverse graph visited : Nat} {label : N → Int} {node : N} {time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (reverseType : ∃ entries keys, before.heap reverse = some (.dictionary entries keys))
    (labels : SourceReverseNodeReadDomain before.heap reverse label)
    (run : SourceRebuildEnterClockRun intervals reverse visited (label node) time before after) :
    SourceReverseNodeReadDomain after.heap reverse label := by
  cases run with
  | @enter visitedHeap afterHeap intervalled cell visit interval reverseWrite =>
    obtain ⟨entries,keys,typed⟩ := reverseType
    have visitFrame : visitedHeap reverse = before.heap reverse := by
      rcases rebuildVisitedInsert_primitive visit with equal | mutation
      · rw [equal]
      · cases mutation with
        | change setTyped =>
          exact replaceObject_other _ _ _ _ (by
            intro equal
            have incompatible := setTyped.symm.trans ((congrArg before.heap equal).symm.trans typed)
            cases incompatible)
    have visitedStorage := maintainedHistory_projection storage (rebuildVisitedInsert_history visit)
    obtain ⟨clock⟩ := visitedStorage.core.clock
    have reverseSame : reverse = clock.reverseAddress := Value.reference.inj clock.reverseReference
    have intervalSame : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have reverseOwned : before.owners reverse = some .reverseDictionary := by
      simpa only [reverseSame] using clock.reverseOwned
    have intervalOwned : before.owners intervals = some .intervalDictionary := by
      simpa only [intervalSame] using clock.intervalOwned
    have intervalFrame : intervalled.heap reverse = visitedHeap reverse := by
      cases interval with
      | store allocate assign =>
        have first := allocateOwned_existingObjects allocate _ _ (visitFrame.trans typed)
        have owned := (allocateOwned_old_frame visitedStorage.core.live reverseOwned allocate).2.trans reverseOwned
        have assigned := (allocateOwned_old_frame visitedStorage.core.live intervalOwned allocate).2.trans intervalOwned
        exact (dictionaryWrite_other_owner_frame assigned owned (by decide) assign).trans first
    exact labels_write (labels_frame labels (intervalFrame.trans visitFrame)) reverseWrite

theorem sourceRebuildPrepare_reverseNodeLabels {before after : OwnedHeap}
    {tree children intervals reverse graph allsources visited : Nat} {order : Option Nat}
    {label : N → Int} {node : N} {time nextTime : Int} {pre prepared : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (reverseType : ∃ entries keys, before.heap reverse = some (.dictionary entries keys))
    (labels : SourceReverseNodeReadDomain before.heap reverse label)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order (label node) time pre
      before prepared nextTime after) : SourceReverseNodeReadDomain after.heap reverse label := by
  cases run with
  | fresh pending clock iterator =>
    have entered := sourceRebuildEnterClock_reverseNodeLabels storage reverseType labels clock
    have current := maintainedHistory_projection storage (sourceRebuildEnterClock_history storage clock)
    obtain ⟨entries,keys,typed⟩ := maintainedHistory_dictionaryType reverseType (sourceRebuildEnterClock_history storage clock)
    cases iterator with
    | native mode source allocate => exact labels_frame entered (allocateOwned_existingObjects allocate _ _ typed)
    | sorted mode source keys enumeration allocate => exact labels_frame entered (allocateOwned_existingObjects allocate _ _ typed)
  | resume initialized => exact labels

private theorem next_labels {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph index : Nat} {order : Option Nat} {pre : Value} {node : Option Int}
    {label : N → Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (reverseType : ∃ entries keys, before.heap reverse = some (.dictionary entries keys))
    (labels : SourceReverseNodeReadDomain before.heap reverse label)
    (run : SourceRebuildNextRun order pre index before.heap node after) : SourceReverseNodeReadDomain after reverse label := by
  obtain ⟨entries,keys,typed⟩ := reverseType
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    exact labels_frame labels (arrayMutation_dictionary _ _ (arraySet_mutation advance) _ _ _ typed)
  | nativeDone => exact labels
  | sortedYield => exact labels
  | sortedDone => exact labels

private theorem exit_labels {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {label : N → Int} {node : N} {time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (reverseType : ∃ entries keys, before.heap reverse = some (.dictionary entries keys))
    (labels : SourceReverseNodeReadDomain before.heap reverse label)
    (run : SourceRebuildExitClockRun intervals reverse (label node) time before after) :
    SourceReverseNodeReadDomain after.heap reverse label := by
  obtain ⟨entries,keys,typed⟩ := reverseType
  cases run with
  | exit lookup slot reverseWrite =>
    exact labels_write (labels_frame labels (arrayMutation_dictionary _ _ (arraySet_mutation slot) _ _ _ typed)) reverseWrite

theorem sourceRebuildScan_reverseNodeLabels {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited index : Nat} {order : Option Nat}
    {label : N → Int} {node : N} {time finalTime : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (reverseType : ∃ entries keys, before.heap reverse = some (.dictionary entries keys))
    (labels : SourceReverseNodeReadDomain before.heap reverse label)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited order
      (label node) time pre index before finalTime after) : SourceReverseNodeReadDomain after.heap reverse label := by
  induction run with
  | skip next guard tail ih =>
    have current := maintainedHistory_projection storage (sourceRebuildNext_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) next)
    exact ih current (maintainedHistory_dictionaryType reverseType (sourceRebuildNext_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) next)) (next_labels storage reverseType labels next)
  | child next guard descend =>
    have current := maintainedHistory_projection storage (sourceRebuildNext_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) next)
    exact labels_frame (next_labels storage reverseType labels next)
      (sourceRebuildDescend_reverseDictionaryFrame current (maintainedHistory_dictionaryType reverseType (sourceRebuildNext_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) next)) descend)
  | exhausted next clock =>
    have current := maintainedHistory_projection storage (sourceRebuildNext_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) next)
    exact exit_labels current (maintainedHistory_dictionaryType reverseType (sourceRebuildNext_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) next))
      (next_labels storage reverseType labels next) clock

theorem sourceReverseNodeReadDomain_labels {heap : Heap} {reverse : Nat} {label : N → Int}
    (domain : SourceReverseNodeReadDomain heap reverse label) : ReverseNodeLabels heap reverse label := by
  intro key value read
  obtain ⟨node,equal⟩ := domain key (.integer value) read
  exact ⟨node,(Value.integer.inj equal).symm⟩

end LNF.Reducible.DfsD3
