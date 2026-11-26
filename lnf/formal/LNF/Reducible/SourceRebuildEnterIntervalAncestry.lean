module

public import LNF.Reducible.SourceRebuildOpenAncestorChain

public section

/-! Partial intervals contain an entry exactly while their post has not yet
passed it. The entry step obtains old open ancestors from actual stack reads. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

@[expose] def SourceIntervalAncestry (heap : Heap) (parents intervals : Nat) : Prop :=
  ∀ a b first second,
    SourceIntervalEntryAt heap intervals a first →
    SourceIntervalEntryAt heap intervals b second → first ≤ second →
    (∀ stamp, SourceIntervalPostAt heap intervals a stamp → second < stamp) →
    Reach (sourceRebuildParentReadEdge heap parents) a b

theorem sourceRebuildEnterClock_intervalAncestry {before after : OwnedHeap}
    {tree children intervals reverse graph parents visited : Nat} {node time : Int}
    {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (visitedOwned : before.owners visited = some privateVisitedRole)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (ancestry : SourceIntervalAncestry before.heap parents intervals)
    (chain : SourceRebuildPendingParentChain before.heap parents rows)
    (activeParent : readSubscript before.heap (.reference parents) (.integer node) =
      some (sourceRebuildPendingParentFrom .none rows))
    (coverage : ∀ candidate, SourceRebuildUnfinishedPost before.heap intervals candidate →
      candidate = node ∨ ∃ row ∈ rows, row.2.1 = candidate)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    SourceIntervalAncestry after.heap parents intervals := by
  have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentField
  have treeFrame := sourceRebuildEnterClock_ownedTreeFrame storage visitedOwned run
  have parentFrame := (treeFrame parents .parentDictionary parentOwned rfl).1
  intro a b first second left right ordered inside
  by_cases rightSame : b = node
  · subst b
    have secondTime := (sourceRebuildEnterClock_nodeEntryAt_iff storage run).mp right
    by_cases leftSame : a = node
    · subst a
      exact .refl
    · have oldLeft := (sourceRebuildEnterClock_otherEntryAt_iff storage shape leftSame run).mp left
      obtain ⟨cell,post,read,array⟩ := oldLeft
      obtain ⟨oldCell,start,oldPost,reference,oldArray,bound,postBound⟩ := shape a _ read
      have same : cell = oldCell := Value.reference.inj reference
      subst oldCell
      have unfinished : SourceRebuildUnfinishedPost before.heap intervals a := by
        cases oldPost with
        | none => exact ⟨cell,start,read,oldArray⟩
        | some stamp =>
          have oldCompleted : SourceIntervalPostAt before.heap intervals a stamp := ⟨cell,.integer start,read,oldArray⟩
          have currentCompleted := (sourceRebuildEnterClock_otherPostAt_iff storage shape leftSame run).mpr oldCompleted
          have strict := inside stamp currentCompleted
          have below := sourceIntervalPostAt_below shape oldCompleted
          omega
      exact sourceRebuildEnterClock_openAncestorChain storage parentField visitedOwned chain activeParent coverage run a unfinished
  · have oldRight := (sourceRebuildEnterClock_otherEntryAt_iff storage shape rightSame run).mp right
    by_cases leftSame : a = node
    · subst a
      have firstTime := (sourceRebuildEnterClock_nodeEntryAt_iff storage run).mp left
      have below := sourceIntervalEntryAt_below shape oldRight
      omega
    · have oldLeft := (sourceRebuildEnterClock_otherEntryAt_iff storage shape leftSame run).mp left
      have oldInside : ∀ stamp, SourceIntervalPostAt before.heap intervals a stamp → second < stamp := by
        intro stamp post
        exact inside stamp ((sourceRebuildEnterClock_otherPostAt_iff storage shape leftSame run).mpr post)
      exact sourceRebuildParentReadReach_frame (ancestry a b first second oldLeft oldRight ordered oldInside) parentFrame

end LNF.Reducible.DfsD3
