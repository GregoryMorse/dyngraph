module

public import LNF.Reducible.SourceRebuildDescentKeyDomain
import LNF.Reducible.SourceDeletionEntryNilComposition

public section

/-! Actual preparation preserves native child-list and parent payloads. Clock
    mutations and iterator allocation derive the frame from BEFORE ownership. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildEnterClock_ownedTreeFrame {before after : OwnedHeap}
    {tree children intervals reverse graph visited : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners visited = some privateVisitedRole)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    OwnedTreeFrame before after := by
  cases run with
  | enter visit interval reverseWrite =>
    have first := visitedInsert_ownedTreeFrame owned visit
    have current := maintainedHistory_projection storage (rebuildVisitedInsert_history visit)
    obtain ⟨clock⟩ := current.core.clock
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have intervalOwned := clock.intervalOwned
    rw [← same] at intervalOwned
    have second := nodeClock_intervalStore_treeFrame current.core.live intervalOwned interval
    have next := maintainedStorage_intervalStore current interval
    exact nodeClock_ownedTreeFrame_trans first
      (nodeClock_ownedTreeFrame_trans second (nodeClock_reverseWrite_treeFrame next reverseWrite))

theorem sourceRebuildPrepare_ownedTreeFrame {before after : OwnedHeap}
    {tree children intervals reverse graph allsources visited : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre prepared : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners visited = some privateVisitedRole)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre before prepared nextTime after) :
    OwnedTreeFrame before after := by
  cases run with
  | fresh pending clock iterator =>
    have first := sourceRebuildEnterClock_ownedTreeFrame storage owned clock
    have current := maintainedHistory_projection storage (sourceRebuildEnterClock_history storage clock)
    cases iterator with
    | native mode source allocate =>
      exact nodeClock_ownedTreeFrame_trans first (ownedTreeFrame_allocation current.core.live allocate)
    | sorted mode source keys enumeration allocate =>
      exact nodeClock_ownedTreeFrame_trans first (ownedTreeFrame_allocation current.core.live allocate)
  | resume initialized => exact fun _ _ _ _ => ⟨rfl,rfl⟩

theorem sourceRebuildPrepare_childParentData {before after : OwnedHeap}
    {tree children intervals reverse graph allsources visited parents : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre prepared : Value}
    {childData : Int → Option (List Value)} {childOrder : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners visited = some privateVisitedRole)
    (parentRead : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (view : SnapshotDictionaryLists before.heap children childData childOrder)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre before prepared nextTime after) :
    SnapshotDictionaryLists after.heap children childData childOrder ∧
    after.heap parents = before.heap parents := by
  have frame := sourceRebuildPrepare_ownedTreeFrame storage owned run
  have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentRead
  exact ⟨nodeClock_childrenData_frame storage.core.children view frame,
    (frame _ .parentDictionary parentOwned rfl).1⟩

end LNF.Reducible.DfsD3
