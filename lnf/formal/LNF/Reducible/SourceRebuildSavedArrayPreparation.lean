module

public import LNF.Reducible.SourceRebuildSavedArrayDescent
import LNF.Reducible.SourceRebuildPrepareStack

public section

/-! Arbitrary saved array contents/ownership through actual clock and iterator
    preparation, using native object types and fresh allocations. -/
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

theorem sourceRebuildEnterClock_savedArray {before after : OwnedHeap}
    {intervals reverse visited stack token : Nat} {node time : Int} {values : List Value}
    (owned : before.owners stack = some (.privateStorage token))
    (typed : before.heap stack = some (.array values))
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    after.owners stack = some (.privateStorage token) ∧ after.heap stack = some (.array values) := by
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

theorem sourceRebuildPre_savedArray {before after : OwnedHeap}
    {graph allsources stack token : Nat} {order : Option Nat} {node : Int} {pre : Value} {values : List Value}
    (owned : before.owners stack = some (.privateStorage token))
    (typed : before.heap stack = some (.array values))
    (run : SourceRebuildPreRun graph allsources order node before pre after) :
    after.owners stack = some (.privateStorage token) ∧ after.heap stack = some (.array values) := by
  cases run with
  | native mode source allocate =>
    exact ⟨allocation_oldOwner typed owned allocate,
      (allocateOwned_existingObjects allocate _ _ typed).trans typed⟩
  | sorted mode source keys enumeration allocate =>
    exact ⟨allocation_oldOwner typed owned allocate,
      (allocateOwned_existingObjects allocate _ _ typed).trans typed⟩

theorem sourceRebuildPrepare_savedArray {before after : OwnedHeap}
    {intervals reverse graph allsources visited stack token : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre cursor : Value} {values : List Value}
    (owned : before.owners stack = some (.privateStorage token))
    (typed : before.heap stack = some (.array values))
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre
      before cursor nextTime after) :
    after.owners stack = some (.privateStorage token) ∧ after.heap stack = some (.array values) := by
  cases run with
  | fresh pending clock iterator =>
    obtain ⟨enteredOwner,enteredTyped⟩ := sourceRebuildEnterClock_savedArray owned typed clock
    exact sourceRebuildPre_savedArray enteredOwner enteredTyped iterator
  | resume => exact ⟨owned,typed⟩

end LNF.Reducible.DfsD3
