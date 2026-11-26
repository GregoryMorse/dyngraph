module

public import LNF.Reducible.SourceRebuildOldParentEntry

public section

/-! The actual virtual-root Python None parent entry survives executed control,
    clock and iterator operations. Descent preservation requires a different key. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SourceRebuildVirtualRootNil (heap : Heap) (tree : Nat) : Prop :=
  ∃ view : ParentDictionaryView heap (.reference tree), view.entries 0 = some .none

theorem sourceRebuildVirtualRootNil_allocate {before after : OwnedHeap}
    {tree address : Nat} {role : StorageRole} {object : Object}
    (attributes : ∃ fields order, before.heap tree = some (.attributes fields order))
    (domain : SourceRebuildVirtualRootNil before.heap tree)
    (run : allocateOwned before address role object = some after) :
    SourceRebuildVirtualRootNil after.heap tree := by
  obtain ⟨view,range⟩ := domain
  obtain ⟨fields,order,typed⟩ := attributes
  have frame := allocateOwned_existingObjects run tree (.attributes fields order) typed
  exact ⟨⟨view.address,view.entries,view.order,(allocateOwned_existingObjects run _ _ view.dictionary).trans view.dictionary,
    by simpa only [readAttribute,frame] using view.fieldRead⟩,range⟩

theorem sourceRebuildVirtualRootNil_treeFrame {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildVirtualRootNil before.heap tree)
    (frame : OwnedTreeFrame before after) :
    SourceRebuildVirtualRootNil after.heap tree := by
  obtain ⟨view,range⟩ := domain
  have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) view.fieldRead
  exact ⟨⟨view.address,view.entries,view.order,(frame _ .parentDictionary parentOwned rfl).1.trans view.dictionary,
    (ownedTreeFrame_attribute frame storage.core.fields.owned "pred").trans view.fieldRead⟩,range⟩

theorem sourceRebuildVirtualRootNil_array {heap after : Heap}
    {tree : Nat}
    (domain : SourceRebuildVirtualRootNil heap tree)
    (run : ArrayMutation heap after) : SourceRebuildVirtualRootNil after tree := by
  obtain ⟨view,range⟩ := domain
  exact ⟨parentDictionary_afterArray view run,range⟩

theorem sourceRebuildVisitedInsert_virtualRootNil {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph : Nat} {receiver value : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildVirtualRootNil before.heap tree)
    (run : visitedInsert before.heap receiver value = some after) :
    SourceRebuildVirtualRootNil after tree := by
  rcases rebuildVisitedInsert_primitive run with same | mutation
  · simpa only [same] using domain
  · obtain ⟨view,range⟩ := domain
    obtain ⟨fields,order,attributes⟩ := storage.core.fields.attributes
    have dictionaryFrame : after view.address = before.heap view.address := by
      cases mutation with
      | change actual =>
        exact replaceObject_other _ _ _ _ (by intro same; have typed := view.dictionary; rw [same,actual] at typed; cases typed)
    exact ⟨⟨view.address,view.entries,view.order,dictionaryFrame.trans view.dictionary,
      by simpa only [readAttribute,setMutation_attributeFrame attributes mutation] using view.fieldRead⟩,range⟩

theorem sourceRebuildEnterClock_virtualRootNil {before after : OwnedHeap}
    {tree children intervals reverse graph visited : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildVirtualRootNil before.heap tree)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    SourceRebuildVirtualRootNil after.heap tree := by
  cases run with
  | enter visit interval reverseWrite =>
    have visitedDomain := sourceRebuildVisitedInsert_virtualRootNil storage domain visit
    have visitedStorage := maintainedHistory_projection storage (rebuildVisitedInsert_history visit)
    obtain ⟨clock⟩ := visitedStorage.core.clock
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have intervalOwned := clock.intervalOwned
    rw [← same] at intervalOwned
    have intervalDomain := sourceRebuildVirtualRootNil_treeFrame visitedStorage visitedDomain
      (nodeClock_intervalStore_treeFrame visitedStorage.core.live intervalOwned interval)
    have intervalStorage := maintainedStorage_intervalStore visitedStorage interval
    exact sourceRebuildVirtualRootNil_treeFrame intervalStorage intervalDomain
      (nodeClock_reverseWrite_treeFrame intervalStorage reverseWrite)

theorem sourceRebuildPrepare_virtualRootNil {before after : OwnedHeap}
    {tree children intervals reverse graph allsources visited : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre prepared : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildVirtualRootNil before.heap tree)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre before prepared nextTime after) :
    SourceRebuildVirtualRootNil after.heap tree := by
  cases run with
  | fresh pending clock iterator =>
    have enteredDomain := sourceRebuildEnterClock_virtualRootNil storage domain clock
    have enteredStorage := maintainedHistory_projection storage (sourceRebuildEnterClock_history storage clock)
    cases iterator with
    | native mode source allocate =>
      exact sourceRebuildVirtualRootNil_allocate enteredStorage.core.fields.attributes enteredDomain allocate
    | sorted mode source keys enumeration allocate =>
      exact sourceRebuildVirtualRootNil_allocate enteredStorage.core.fields.attributes enteredDomain allocate
  | resume initialized => exact domain

theorem sourceRebuildNext_virtualRootNil {heap after : Heap}
    {tree index : Nat} {order : Option Nat} {pre : Value} {result : Option Int}
    (domain : SourceRebuildVirtualRootNil heap tree)
    (run : SourceRebuildNextRun order pre index heap result after) :
    SourceRebuildVirtualRootNil after tree := by
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    exact sourceRebuildVirtualRootNil_array domain (arraySet_mutation advance)
  | nativeDone => exact domain
  | sortedYield => exact domain
  | sortedDone => exact domain

theorem sourceRebuildExitClock_virtualRootNil {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildVirtualRootNil before.heap tree)
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    SourceRebuildVirtualRootNil after.heap tree := by
  cases run with
  | exit lookup slot reverseWrite =>
    have slotted := sourceRebuildVirtualRootNil_array domain (arraySet_mutation slot)
    have current := maintainedStorage_array storage (arraySet_mutation slot)
    exact sourceRebuildVirtualRootNil_treeFrame current slotted
      (nodeClock_reverseWrite_treeFrame current reverseWrite)


theorem sourceRebuildDescend_virtualRootNil {before after : OwnedHeap}
    {tree children intervals reverse graph stack : Nat} {parent child : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildVirtualRootNil before.heap tree)
    (different : (0 : Int) ≠ child)
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    SourceRebuildVirtualRootNil after.heap tree := by
  obtain ⟨view,entry⟩ := domain
  obtain ⟨next,address,same⟩ := sourceRebuildDescend_oldParentEntry storage view different run
  exact ⟨next,same.trans entry⟩

end LNF.Reducible.DfsD3
