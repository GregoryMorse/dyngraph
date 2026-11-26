module

public import LNF.Reducible.SourceRebuildOrderedBrackets
import LNF.Reducible.SourceRebuildCompletedPosts

public section

/-! Fresh entry is after every earlier closed endpoint. Native iterator
allocation then preserves the bracket invariant. These are source transitions. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildEnterClock_orderedBrackets {before after : OwnedHeap}
    {tree children intervals reverse graph visited : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (brackets : SourceRebuildOrderedBrackets before.heap intervals)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    SourceRebuildOrderedBrackets after.heap intervals := by
  have rawShape : SourceIntervalPayloadShape before.heap intervals := by
    intro candidate value read
    obtain ⟨cell,start,post,reference,array,_,_⟩ := shape candidate value read
    exact ⟨cell,start,post,reference,array⟩
  constructor
  · intro a b first last otherFirst otherLast leftEntry leftPost rightEntry rightPost
    have leftDifferent : a ≠ node := by
      intro same
      subst a
      exact sourceRebuildEnterClock_noNodePost storage run leftPost
    have rightDifferent : b ≠ node := by
      intro same
      subst b
      exact sourceRebuildEnterClock_noNodePost storage run rightPost
    exact brackets.1 a b first last otherFirst otherLast
      ((sourceRebuildEnterClock_otherEntryAt_iff storage shape leftDifferent run).mp leftEntry)
      ((sourceRebuildEnterClock_otherPostAt_iff storage shape leftDifferent run).mp leftPost)
      ((sourceRebuildEnterClock_otherEntryAt_iff storage shape rightDifferent run).mp rightEntry)
      ((sourceRebuildEnterClock_otherPostAt_iff storage shape rightDifferent run).mp rightPost)
  · intro closed first last candidate entry closedEntry closedPost candidateOpen candidateEntry
    have different : closed ≠ node := by
      intro same
      subst closed
      exact sourceRebuildEnterClock_noNodePost storage run closedPost
    have oldEntry := (sourceRebuildEnterClock_otherEntryAt_iff storage shape different run).mp closedEntry
    have oldPost := (sourceRebuildEnterClock_otherPostAt_iff storage shape different run).mp closedPost
    by_cases fresh : candidate = node
    · subst candidate
      have timestamp := (sourceRebuildEnterClock_nodeEntryAt_iff storage run).mp candidateEntry
      have bound := sourceIntervalPostAt_below shape oldPost
      exact Or.inr (by omega)
    · exact brackets.2 closed first last candidate entry oldEntry oldPost
        (sourceRebuildEnterClock_unfinishedOther storage rawShape fresh run candidateOpen)
        ((sourceRebuildEnterClock_otherEntryAt_iff storage shape fresh run).mp candidateEntry)

theorem sourceRebuildPrepare_orderedBrackets {before after : OwnedHeap}
    {tree children intervals reverse graph allsources visited : Nat}
    {node time nextTime : Int} {pre prepared : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (brackets : SourceRebuildOrderedBrackets before.heap intervals)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
      before prepared nextTime after) : SourceRebuildOrderedBrackets after.heap intervals := by
  cases run with
  | fresh pending clock iterator =>
    have currentBrackets := sourceRebuildEnterClock_orderedBrackets storage shape brackets clock
    have current := maintainedHistory_projection storage (sourceRebuildEnterClock_history storage clock)
    cases iterator with
    | native mode source allocate =>
      exact sourceRebuildOrderedBrackets_ofFrames currentBrackets
        (fun _ _ => (sourceRebuildAllocation_entryAt_iff current allocate).mp)
        (fun _ _ => (sourceRebuildAllocation_postAt_iff current allocate).mp)
        (fun _ => (sourceRebuildAllocation_unfinishedPost_iff current allocate).mp)
    | sorted mode => cases mode
  | resume ready => exact brackets

end LNF.Reducible.DfsD3
