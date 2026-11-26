module

public import LNF.Reducible.SourceCallerConstructedPostInjective

public section

/-! Every native entry differs from every native post. The executed timestamp
is above all prior entries/posts, and both observations refer to actual cells. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SourceIntervalEventsDistinct (heap : Heap) (intervals : Nat) : Prop :=
  ∀ a b stamp, SourceIntervalEntryAt heap intervals a stamp →
    SourceIntervalPostAt heap intervals b stamp → False

theorem sourceIntervalEventsDistinct_ofFrames {heap after : Heap} {intervals : Nat}
    (distinct : SourceIntervalEventsDistinct heap intervals)
    (entryFrame : ∀ node stamp, SourceIntervalEntryAt after intervals node stamp ↔ SourceIntervalEntryAt heap intervals node stamp)
    (postFrame : ∀ node stamp, SourceIntervalPostAt after intervals node stamp ↔ SourceIntervalPostAt heap intervals node stamp) :
    SourceIntervalEventsDistinct after intervals := by
  intro a b stamp entry post
  exact distinct a b stamp ((entryFrame a stamp).mp entry) ((postFrame b stamp).mp post)

theorem sourceRebuildEnterClock_eventsDistinct {before after : OwnedHeap}
    {tree children intervals reverse graph visited : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (distinct : SourceIntervalEventsDistinct before.heap intervals)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    SourceIntervalEventsDistinct after.heap intervals := by
  intro a b stamp entry post
  by_cases postNew : b = node
  · subst b
    exact sourceRebuildEnterClock_noNodePost storage run post
  · have previousPost := (sourceRebuildEnterClock_otherPostAt_iff storage shape postNew run).mp post
    by_cases entryNew : a = node
    · subst a
      have equal := (sourceRebuildEnterClock_nodeEntryAt_iff storage run).mp entry
      have below := sourceIntervalPostAt_below shape previousPost
      omega
    · exact distinct a b stamp
        ((sourceRebuildEnterClock_otherEntryAt_iff storage shape entryNew run).mp entry) previousPost

theorem sourceRebuildExitClock_eventsDistinct {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (distinct : SourceIntervalEventsDistinct before.heap intervals)
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    SourceIntervalEventsDistinct after.heap intervals := by
  intro a b stamp entry post
  have previousEntry := (sourceRebuildExitClock_entryAt_iff storage shape run).mp entry
  by_cases postNew : b = node
  · subst b
    have equal := (sourceRebuildExitClock_nodePostAt_iff storage shape run).mp post
    have below := sourceIntervalEntryAt_below shape previousEntry
    omega
  · exact distinct a b stamp previousEntry
      ((sourceRebuildExitClock_otherPostAt_iff storage shape postNew run).mp post)

theorem sourceRebuildPrepare_eventsDistinct {before after : OwnedHeap}
    {tree children intervals reverse graph allsources visited : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre prepared : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (distinct : SourceIntervalEventsDistinct before.heap intervals)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre
      before prepared nextTime after) : SourceIntervalEventsDistinct after.heap intervals := by
  cases run with
  | fresh pending clock iterator =>
    have currentDistinct := sourceRebuildEnterClock_eventsDistinct storage shape distinct clock
    have current := maintainedHistory_projection storage (sourceRebuildEnterClock_history storage clock)
    cases iterator with
    | native mode source allocate =>
      exact sourceIntervalEventsDistinct_ofFrames currentDistinct
        (fun _ _ => sourceRebuildAllocation_entryAt_iff current allocate)
        (fun _ _ => sourceRebuildAllocation_postAt_iff current allocate)
    | sorted mode source keys enumeration allocate =>
      exact sourceIntervalEventsDistinct_ofFrames currentDistinct
        (fun _ _ => sourceRebuildAllocation_entryAt_iff current allocate)
        (fun _ _ => sourceRebuildAllocation_postAt_iff current allocate)
  | resume initialized => exact distinct

end LNF.Reducible.DfsD3
