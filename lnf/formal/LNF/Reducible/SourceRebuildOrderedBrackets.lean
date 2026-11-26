module

public import LNF.Reducible.SourceWholeRebuildEntryOrderRows
public import LNF.Reducible.SourceRebuildPostInjective

public section

/-! The ordered-bracket invariant is the remaining finite dependency of native
interval laminarity. Completed intervals are laminar; no completed interval
contains an entry which is still open. Actual exit closes only the active row. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SourceIntervalCompletedLaminar (heap : Heap) (intervals : Nat) : Prop :=
  ∀ a b first last otherFirst otherLast,
    SourceIntervalEntryAt heap intervals a first → SourceIntervalPostAt heap intervals a last →
    SourceIntervalEntryAt heap intervals b otherFirst → SourceIntervalPostAt heap intervals b otherLast →
    (first ≤ otherFirst ∧ otherLast ≤ last) ∨ (otherFirst ≤ first ∧ last ≤ otherLast) ∨
      last < otherFirst ∨ otherLast < first

@[expose] def SourceIntervalClosedExcludesOpen (heap : Heap) (intervals : Nat) : Prop :=
  ∀ closed first last active entry,
    SourceIntervalEntryAt heap intervals closed first → SourceIntervalPostAt heap intervals closed last →
    SourceRebuildUnfinishedPost heap intervals active → SourceIntervalEntryAt heap intervals active entry →
      entry < first ∨ last < entry

@[expose] def SourceRebuildOrderedBrackets (heap : Heap) (intervals : Nat) : Prop :=
  SourceIntervalCompletedLaminar heap intervals ∧ SourceIntervalClosedExcludesOpen heap intervals

theorem sourceIntervalEntryAt_functional {heap : Heap} {intervals : Nat} {node first second : Int}
    (left : SourceIntervalEntryAt heap intervals node first)
    (right : SourceIntervalEntryAt heap intervals node second) : first = second := by
  obtain ⟨cell,post,read,array⟩ := left
  obtain ⟨other,otherPost,otherRead,otherArray⟩ := right
  have same : cell = other := Value.reference.inj (Option.some.inj (read.symm.trans otherRead))
  subst other
  have equal := Option.some.inj (array.symm.trans otherArray)
  exact Value.integer.inj (List.cons.inj (Object.array.inj equal)).1

theorem sourceRebuildUnfinishedPost_entry {heap : Heap} {intervals : Nat} {node : Int}
    (openPost : SourceRebuildUnfinishedPost heap intervals node) :
    ∃ entry, SourceIntervalEntryAt heap intervals node entry := by
  obtain ⟨cell,entry,read,array⟩ := openPost
  exact ⟨entry,cell,.none,read,array⟩

theorem sourceRebuildOrderedBrackets_ofFrames {heap after : Heap} {intervals : Nat}
    (brackets : SourceRebuildOrderedBrackets heap intervals)
    (entryFrame : ∀ node stamp, SourceIntervalEntryAt after intervals node stamp → SourceIntervalEntryAt heap intervals node stamp)
    (postFrame : ∀ node stamp, SourceIntervalPostAt after intervals node stamp → SourceIntervalPostAt heap intervals node stamp)
    (openFrame : ∀ node, SourceRebuildUnfinishedPost after intervals node → SourceRebuildUnfinishedPost heap intervals node) :
    SourceRebuildOrderedBrackets after intervals := by
  constructor
  · intro a b first last otherFirst otherLast leftEntry leftPost rightEntry rightPost
    exact brackets.1 a b first last otherFirst otherLast (entryFrame a first leftEntry) (postFrame a last leftPost)
      (entryFrame b otherFirst rightEntry) (postFrame b otherLast rightPost)
  · intro closed first last active entry closedEntry closedPost activeOpen activeEntry
    exact brackets.2 closed first last active entry (entryFrame closed first closedEntry) (postFrame closed last closedPost)
      (openFrame active activeOpen) (entryFrame active entry activeEntry)

theorem sourceRebuildExitClock_orderedBrackets {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {node time : Int}
    {rows : List RebuildPendingRow} {visited : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (brackets : SourceRebuildOrderedBrackets before.heap intervals)
    (activeOpen : SourceRebuildUnfinishedPost before.heap intervals node)
    (initialized : SourceRebuildInitializedKeyRows rows visited)
    (coverage : ∀ candidate, SourceRebuildUnfinishedPost before.heap intervals candidate →
      candidate = node ∨ ∃ row ∈ rows, row.2.1 = candidate)
    (activeAfter : SourceRebuildActiveEntryAfter before.heap intervals rows node)
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    SourceRebuildOrderedBrackets after.heap intervals := by
  obtain ⟨activeStart,activeEntry⟩ := sourceRebuildUnfinishedPost_entry activeOpen
  have entryFrame := fun candidate start => (sourceRebuildExitClock_entryAt_iff (candidate := candidate) (start := start) storage shape run).mp
  have rawShape : SourceIntervalPayloadShape before.heap intervals := by
    intro candidate value read
    obtain ⟨cell,start,post,reference,array,_,_⟩ := shape candidate value read
    exact ⟨cell,start,post,reference,array⟩
  have remainingEarlier : ∀ candidate entry,
      SourceRebuildUnfinishedPost after.heap intervals candidate →
      SourceIntervalEntryAt after.heap intervals candidate entry → entry < activeStart := by
    intro candidate entry candidateOpen candidateEntry
    have different : candidate ≠ node := by
      intro same
      subst candidate
      exact sourceRebuildExitClock_postClosed storage rawShape run candidateOpen
    have oldOpen := sourceRebuildExitClock_unfinishedPost storage rawShape different run candidateOpen
    obtain same | ⟨row,member,equal⟩ := coverage candidate oldOpen
    · exact False.elim (different same)
    · have oldEntry := entryFrame candidate entry candidateEntry
      rw [← equal] at oldEntry
      exact activeAfter row member (initialized row member).1 entry activeStart oldEntry activeEntry
  constructor
  · intro a b first last otherFirst otherLast leftEntry leftPost rightEntry rightPost
    have leftBefore := entryFrame a first leftEntry
    have rightBefore := entryFrame b otherFirst rightEntry
    by_cases leftNew : a = node
    · subst a
      have leftStart := sourceIntervalEntryAt_functional leftBefore activeEntry
      have leftEnd := (sourceRebuildExitClock_nodePostAt_iff storage shape run).mp leftPost
      by_cases rightNew : b = node
      · subst b
        have rightStart := sourceIntervalEntryAt_functional rightBefore activeEntry
        have rightEnd := (sourceRebuildExitClock_nodePostAt_iff storage shape run).mp rightPost
        exact Or.inl ⟨by omega,by omega⟩
      · have oldRight := (sourceRebuildExitClock_otherPostAt_iff storage shape rightNew run).mp rightPost
        have below := sourceIntervalPostAt_below shape oldRight
        obtain later | earlier := brackets.2 b otherFirst otherLast node activeStart rightBefore oldRight activeOpen activeEntry
        · exact Or.inl ⟨by omega,by omega⟩
        · exact Or.inr (Or.inr (Or.inr (by omega)))
    · have oldLeft := (sourceRebuildExitClock_otherPostAt_iff storage shape leftNew run).mp leftPost
      by_cases rightNew : b = node
      · subst b
        have rightStart := sourceIntervalEntryAt_functional rightBefore activeEntry
        have rightEnd := (sourceRebuildExitClock_nodePostAt_iff storage shape run).mp rightPost
        have below := sourceIntervalPostAt_below shape oldLeft
        obtain later | earlier := brackets.2 a first last node activeStart leftBefore oldLeft activeOpen activeEntry
        · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
        · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact brackets.1 a b first last otherFirst otherLast leftBefore oldLeft rightBefore
          ((sourceRebuildExitClock_otherPostAt_iff storage shape rightNew run).mp rightPost)
  · intro closed first last candidate entry closedEntry closedPost candidateOpen candidateEntry
    have oldEntry := entryFrame closed first closedEntry
    by_cases isNew : closed = node
    · subst closed
      have startSame := sourceIntervalEntryAt_functional oldEntry activeEntry
      have earlier := remainingEarlier candidate entry candidateOpen candidateEntry
      exact Or.inl (by omega)
    · have oldPost := (sourceRebuildExitClock_otherPostAt_iff storage shape isNew run).mp closedPost
      have different : candidate ≠ node := by
        intro same
        subst candidate
        exact sourceRebuildExitClock_postClosed storage rawShape run candidateOpen
      exact brackets.2 closed first last candidate entry oldEntry oldPost
        (sourceRebuildExitClock_unfinishedPost storage rawShape different run candidateOpen)
        (entryFrame candidate entry candidateEntry)

end LNF.Reducible.DfsD3
