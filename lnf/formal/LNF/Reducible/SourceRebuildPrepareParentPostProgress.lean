module

public import LNF.Reducible.SourceRebuildParentPostProgress

public section

/-! Entry opens its own payload and preserves every other interval. Native
preparation adds only the owned iterator allocation after that actual entry. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildEnterClock_parentPostProgress {before after : OwnedHeap}
    {tree children intervals reverse graph parents visited : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (visitedOwned : before.owners visited = some privateVisitedRole)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (progress : SourceRebuildParentPostProgress before.heap parents intervals)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    SourceRebuildParentPostProgress after.heap parents intervals := by
  have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentField
  have treeFrame := sourceRebuildEnterClock_ownedTreeFrame storage visitedOwned run
  have parentFrame := (treeFrame parents .parentDictionary parentOwned rfl).1
  intro child parent stamp parentRead post
  have oldRead : readSubscript before.heap (.reference parents) (.integer child) = some (.integer parent) := by
    simpa only [readSubscript,parentFrame] using parentRead
  by_cases childSame : child = node
  · subst child
    exact False.elim (sourceRebuildEnterClock_noNodePost storage run post)
  · by_cases parentSame : parent = node
    · subst parent
      obtain ⟨cell,read,array⟩ := sourceRebuildEnterClock_intervalEntry storage run
      exact Or.inl ⟨cell,time,read,array⟩
    · have oldPost := (sourceRebuildEnterClock_otherPostAt_iff storage shape childSame run).mp post
      rcases progress child parent stamp oldRead oldPost with unfinished | completed
      · exact Or.inl (sourceRebuildEnterClock_otherUnfinishedPost storage parentSame run unfinished)
      · obtain ⟨parentStamp,parentPost,strict⟩ := completed
        exact Or.inr ⟨parentStamp,(sourceRebuildEnterClock_otherPostAt_iff storage shape parentSame run).mpr parentPost,strict⟩

theorem sourceRebuildPrepare_parentPostProgress {before after : OwnedHeap}
    {tree children intervals reverse graph parents allsources visited : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre prepared : Value}
    {parentData : Int → Option Value} {parentOrder : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (visitedOwned : before.owners visited = some privateVisitedRole)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (progress : SourceRebuildParentPostProgress before.heap parents intervals)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre
      before prepared nextTime after) :
    SourceRebuildParentPostProgress after.heap parents intervals := by
  cases run with
  | fresh pending clock iterator =>
    have entered := sourceRebuildEnterClock_parentPostProgress storage parentField visitedOwned shape progress clock
    have current := maintainedHistory_projection storage (sourceRebuildEnterClock_history storage clock)
    have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentField
    have treeFrame := sourceRebuildEnterClock_ownedTreeFrame storage visitedOwned clock
    have parentFrame := (treeFrame parents .parentDictionary parentOwned rfl).1
    cases iterator with
    | native mode source allocate =>
      exact sourceRebuildAllocation_parentPostProgress current (parentFrame.trans parentTyped) entered allocate
    | sorted mode source keys enumeration allocate =>
      exact sourceRebuildAllocation_parentPostProgress current (parentFrame.trans parentTyped) entered allocate
  | resume initialized => exact progress

end LNF.Reducible.DfsD3
