module

public import LNF.Reducible.SourceRebuildPrivateStack

public section

/-! Stack payload/ownership through actual clock and iterator preparation,
    and empty-stack separation from actual native cursor advancement. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem allocation_oldOwner {before after : OwnedHeap}
    {address location : Nat} {role oldRole : StorageRole} {object oldObject : Object}
    (typed : before.heap location = some oldObject)
    (owned : before.owners location = some oldRole)
    (run : allocateOwned before address role object = some after) :
    after.owners location = some oldRole := by
  have different : location ≠ address := by
    intro same
    have fresh := allocateOwned_fresh run
    rw [← same,typed] at fresh
    cases fresh
  obtain ⟨heap,owners⟩ := allocateOwned_result run
  simpa [owners,different] using owned

theorem sourceRebuildEnterClock_privateStack {before after : OwnedHeap}
    {intervals reverse visited stack : Nat} {node time : Int} {values : List Value}
    (owned : before.owners stack = some (.privateStorage 2))
    (typed : before.heap stack = some (.array values))
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    after.owners stack = some (.privateStorage 2) ∧ after.heap stack = some (.array values) := by
  have finalTyped := sourceRebuildEnterClock_arrayContents typed run
  cases run with
  | @enter visitedHeap afterHeap intervalled cell visit interval reverseWrite =>
    obtain ⟨previous,current,visitedTyped,currentTyped,membership⟩ := rebuildVisitedInsert_membership visit
    have different : stack ≠ visited := by
      intro same
      rw [same,visitedTyped] at typed
      cases typed
    have visitedStack := (visitedInsert_otherSetFrame different visit).trans typed
    cases interval with
    | @store allocated assigned allocate assign =>
      have allocatedOwner := allocation_oldOwner (before := ⟨visitedHeap,before.owners⟩)
        (after := allocated) visitedStack owned allocate
      exact ⟨allocatedOwner,finalTyped⟩

theorem sourceRebuildPre_privateStack {before after : OwnedHeap}
    {graph allsources stack : Nat} {order : Option Nat} {node : Int} {pre : Value} {values : List Value}
    (owned : before.owners stack = some (.privateStorage 2))
    (typed : before.heap stack = some (.array values))
    (run : SourceRebuildPreRun graph allsources order node before pre after) :
    after.owners stack = some (.privateStorage 2) ∧ after.heap stack = some (.array values) := by
  cases run with
  | native mode source allocate =>
    exact ⟨allocation_oldOwner typed owned allocate,
      (allocateOwned_existingObjects allocate _ _ typed).trans typed⟩
  | sorted mode source keys enumeration allocate =>
    exact ⟨allocation_oldOwner typed owned allocate,
      (allocateOwned_existingObjects allocate _ _ typed).trans typed⟩

theorem sourceRebuildPrepare_privateStack {before after : OwnedHeap}
    {intervals reverse graph allsources visited stack : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre cursor : Value} {values : List Value}
    (owned : before.owners stack = some (.privateStorage 2))
    (typed : before.heap stack = some (.array values))
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre
      before cursor nextTime after) :
    after.owners stack = some (.privateStorage 2) ∧ after.heap stack = some (.array values) := by
  cases run with
  | fresh pending clock iterator =>
    obtain ⟨enteredOwner,enteredTyped⟩ := sourceRebuildEnterClock_privateStack owned typed clock
    exact sourceRebuildPre_privateStack enteredOwner enteredTyped iterator
  | resume => exact ⟨owned,typed⟩

theorem sourceRebuildNativeNext_emptyStack {heap after : Heap}
    {stack cursor localIndex : Nat} {receiver : Value} {index : Int} {result : Option Int}
    (empty : heap stack = some (.array []))
    (cursorTyped : heap cursor = some (.array [receiver,.integer index]))
    (run : SourceRebuildNextRun none (.reference cursor) localIndex heap result after) :
    after stack = some (.array []) := by
  have different : stack ≠ cursor := by
    intro same
    rw [same,cursorTyped] at empty
    cases empty
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    rw [arraySet_result cursorTyped advance]
    exact (replaceObject_other _ _ _ _ different).trans empty
  | nativeDone => exact empty
  | sortedYield mode => cases mode
  | sortedDone mode => cases mode

theorem sourceRebuildRootPrepare_nextEmptyStack {before prepared : OwnedHeap} {after : Heap}
    {intervals reverse graph allsources visited stack localIndex : Nat} {time nextTime : Int}
    {cursor : Value} {result : Option Int} {roots : List Value}
    (owned : before.owners stack = some (.privateStorage 2))
    (empty : before.heap stack = some (.array []))
    (rootsTyped : before.heap allsources = some (.array roots))
    (prepare : SourceRebuildPrepareRun intervals reverse graph allsources visited none 0 time .none
      before cursor nextTime prepared)
    (next : SourceRebuildNextRun none cursor localIndex prepared.heap result after) :
    nextTime = time + 1 ∧ prepared.owners stack = some (.privateStorage 2) ∧
      after stack = some (.array []) := by
  obtain ⟨clock,address,receiver,cursorTyped,rootContents⟩ :=
    sourceRebuildRootPrepare_realCursor rootsTyped prepare
  obtain ⟨stackOwner,stackEmpty⟩ := sourceRebuildPrepare_privateStack owned empty prepare
  subst cursor
  exact ⟨clock,stackOwner,sourceRebuildNativeNext_emptyStack stackEmpty cursorTyped next⟩

end LNF.Reducible.DfsD3
