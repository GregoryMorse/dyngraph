module

public import LNF.Reducible.SourceRebuildParentPayloadLabels
import LNF.Reducible.SourceRebuildScanTreeRows

public section

/-! Executed preparation, iterator steps and scans preserve parent labels.
    The active semantic parent supplies the value of an actual descent write. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRebuildParentPayloadLabelDomain_treeFrame {N : Type u} {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {label : N → Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildParentPayloadLabelDomain before.heap tree label)
    (frame : OwnedTreeFrame before after) :
    SourceRebuildParentPayloadLabelDomain after.heap tree label := by
  obtain ⟨view,range⟩ := domain
  have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) view.fieldRead
  exact ⟨⟨view.address,view.entries,view.order,(frame _ .parentDictionary parentOwned rfl).1.trans view.dictionary,
    (ownedTreeFrame_attribute frame storage.core.fields.owned "pred").trans view.fieldRead⟩,range⟩

theorem sourceRebuildParentPayloadLabelDomain_array {N : Type u} {heap after : Heap}
    {tree : Nat} {label : N → Int}
    (domain : SourceRebuildParentPayloadLabelDomain heap tree label)
    (run : ArrayMutation heap after) : SourceRebuildParentPayloadLabelDomain after tree label := by
  obtain ⟨view,range⟩ := domain
  exact ⟨parentDictionary_afterArray view run,range⟩

theorem sourceRebuildVisitedInsert_parentPayloadLabelDomain {N : Type u} {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph : Nat} {label : N → Int} {receiver value : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildParentPayloadLabelDomain before.heap tree label)
    (run : visitedInsert before.heap receiver value = some after) :
    SourceRebuildParentPayloadLabelDomain after tree label := by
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

theorem sourceRebuildEnterClock_parentPayloadLabelDomain {N : Type u} {before after : OwnedHeap}
    {tree children intervals reverse graph visited : Nat} {label : N → Int} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildParentPayloadLabelDomain before.heap tree label)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    SourceRebuildParentPayloadLabelDomain after.heap tree label := by
  cases run with
  | enter visit interval reverseWrite =>
    have visitedDomain := sourceRebuildVisitedInsert_parentPayloadLabelDomain storage domain visit
    have visitedStorage := maintainedHistory_projection storage (rebuildVisitedInsert_history visit)
    obtain ⟨clock⟩ := visitedStorage.core.clock
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have intervalOwned := clock.intervalOwned
    rw [← same] at intervalOwned
    have intervalDomain := sourceRebuildParentPayloadLabelDomain_treeFrame visitedStorage visitedDomain
      (nodeClock_intervalStore_treeFrame visitedStorage.core.live intervalOwned interval)
    have intervalStorage := maintainedStorage_intervalStore visitedStorage interval
    exact sourceRebuildParentPayloadLabelDomain_treeFrame intervalStorage intervalDomain
      (nodeClock_reverseWrite_treeFrame intervalStorage reverseWrite)

theorem sourceRebuildPrepare_parentPayloadLabelDomain {N : Type u} {before after : OwnedHeap}
    {tree children intervals reverse graph allsources visited : Nat} {label : N → Int} {order : Option Nat}
    {node time nextTime : Int} {pre prepared : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildParentPayloadLabelDomain before.heap tree label)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre before prepared nextTime after) :
    SourceRebuildParentPayloadLabelDomain after.heap tree label := by
  cases run with
  | fresh pending clock iterator =>
    have enteredDomain := sourceRebuildEnterClock_parentPayloadLabelDomain storage domain clock
    have enteredStorage := maintainedHistory_projection storage (sourceRebuildEnterClock_history storage clock)
    cases iterator with
    | native mode source allocate =>
      exact sourceRebuildParentPayloadLabelDomain_allocate enteredStorage.core.fields.attributes enteredDomain allocate
    | sorted mode source keys enumeration allocate =>
      exact sourceRebuildParentPayloadLabelDomain_allocate enteredStorage.core.fields.attributes enteredDomain allocate
  | resume initialized => exact domain

theorem sourceRebuildNext_parentPayloadLabelDomain {N : Type u} {heap after : Heap}
    {tree index : Nat} {label : N → Int} {order : Option Nat} {pre : Value} {result : Option Int}
    (domain : SourceRebuildParentPayloadLabelDomain heap tree label)
    (run : SourceRebuildNextRun order pre index heap result after) :
    SourceRebuildParentPayloadLabelDomain after tree label := by
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    exact sourceRebuildParentPayloadLabelDomain_array domain (arraySet_mutation advance)
  | nativeDone => exact domain
  | sortedYield => exact domain
  | sortedDone => exact domain

theorem sourceRebuildExitClock_parentPayloadLabelDomain {N : Type u} {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {label : N → Int} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildParentPayloadLabelDomain before.heap tree label)
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    SourceRebuildParentPayloadLabelDomain after.heap tree label := by
  cases run with
  | exit lookup slot reverseWrite =>
    have slotted := sourceRebuildParentPayloadLabelDomain_array domain (arraySet_mutation slot)
    have current := maintainedStorage_array storage (arraySet_mutation slot)
    exact sourceRebuildParentPayloadLabelDomain_treeFrame current slotted
      (nodeClock_reverseWrite_treeFrame current reverseWrite)

theorem sourceRebuildScan_parentPayloadLabelDomain {N : Type u} {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited localIndex : Nat} {label : N → Int}
    {root parent : N} {order : Option Nat} {time finalTime : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildParentPayloadLabelDomain before.heap tree label)
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer (label root)))
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited order
      (label parent) time pre localIndex before finalTime after) :
    SourceRebuildParentPayloadLabelDomain after.heap tree label := by
  induction run with
  | skip next guard tail ih =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    obtain ⟨fields,keys,attributes⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributes history
    dsimp only at frame
    exact ih (maintainedHistory_projection storage history)
      (sourceRebuildNext_parentPayloadLabelDomain domain next)
      (by simpa only [readAttribute,frame] using rootRead)
  | child next guard descend =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    obtain ⟨fields,keys,attributes⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributes history
    dsimp only at frame
    exact sourceRebuildDescend_parentPayloadLabelDomain (maintainedHistory_projection storage history)
      (sourceRebuildNext_parentPayloadLabelDomain domain next)
      (by simpa only [readAttribute,frame] using rootRead) descend
  | exhausted next clock =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    exact sourceRebuildExitClock_parentPayloadLabelDomain (maintainedHistory_projection storage history)
      (sourceRebuildNext_parentPayloadLabelDomain domain next) clock

end LNF.Reducible.DfsD3
