module

public import LNF.Reducible.SourceRebuildPrepareTreeRows

public section

/-! Existing native row domains survive actual scan, pop and finite while.
These conservation lemmas do not supply seed/visited/caller provenance. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildArrayMutation_treeRowDomain {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph : Nat} {candidate : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildTreeRowDomain before.heap tree children candidate)
    (run : ArrayMutation before.heap after) :
    SourceRebuildTreeRowDomain after tree children candidate := by
  obtain ⟨address,entries,order,reference,typed,owned⟩ := storage.core.children.dictionary
  have same : address = children := Value.reference.inj reference.symm
  subst address
  have childFrame := arrayMutation_dictionary _ _ run _ _ _ typed
  obtain ⟨value,read⟩ := domain.childKey
  obtain ⟨view,parent,entry⟩ := domain.parentRow
  let next : ParentDictionaryView after (.reference tree) :=
    ⟨view.address,view.entries,view.order,
      (arrayMutation_dictionary _ _ run _ _ _ view.dictionary).trans view.dictionary,
      (arrayMutation_attribute_read _ _ run (.reference tree) "pred").trans view.fieldRead⟩
  exact ⟨⟨value,by simpa only [readSubscript,childFrame] using read⟩,⟨next,parent,entry⟩⟩

theorem sourceRebuildNext_treeRowDomain {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph index : Nat} {order : Option Nat}
    {pre : Value} {result : Option Int} {candidate : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildTreeRowDomain before.heap tree children candidate)
    (run : SourceRebuildNextRun order pre index before.heap result after) :
    SourceRebuildTreeRowDomain after tree children candidate := by
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    exact sourceRebuildArrayMutation_treeRowDomain storage domain (arraySet_mutation advance)
  | nativeDone => exact domain
  | sortedYield => exact domain
  | sortedDone => exact domain

theorem sourceRebuildExitClock_treeRowDomain {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {node time candidate : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildTreeRowDomain before.heap tree children candidate)
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    SourceRebuildTreeRowDomain after.heap tree children candidate := by
  cases run with
  | exit lookup slot reverseWrite =>
    have mutation := arraySet_mutation slot
    have slottedDomain := sourceRebuildArrayMutation_treeRowDomain storage domain mutation
    have slottedStorage := maintainedStorage_array storage mutation
    exact sourceRebuildTreeRowDomain_treeFrame slottedStorage slottedDomain
      (nodeClock_reverseWrite_treeFrame slottedStorage reverseWrite)

theorem sourceRebuildScan_treeRowDomain {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited index : Nat} {order : Option Nat}
    {node time finalTime candidate : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildTreeRowDomain before.heap tree children candidate)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited order node time pre
      index before finalTime after) :
    SourceRebuildTreeRowDomain after.heap tree children candidate := by
  induction run with
  | skip next guard tail ih =>
    have nextDomain := sourceRebuildNext_treeRowDomain storage domain next
    have nextStorage := maintainedHistory_projection storage (sourceRebuildNext_history next)
    exact ih nextStorage nextDomain
  | child next guard descend =>
    have nextDomain := sourceRebuildNext_treeRowDomain storage domain next
    have nextStorage := maintainedHistory_projection storage (sourceRebuildNext_history next)
    exact sourceRebuildDescend_existingRowDomains nextStorage nextDomain descend
  | exhausted next clock =>
    have nextDomain := sourceRebuildNext_treeRowDomain storage domain next
    have nextStorage := maintainedHistory_projection storage (sourceRebuildNext_history next)
    exact sourceRebuildExitClock_treeRowDomain nextStorage nextDomain clock

theorem sourceRebuildPop_treeRowDomain {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph : Nat} {receiver value : Value} {candidate : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildTreeRowDomain before.heap tree children candidate)
    (run : arrayPopLast before.heap receiver = some (value,after)) :
    SourceRebuildTreeRowDomain after tree children candidate :=
  sourceRebuildArrayMutation_treeRowDomain storage domain (rebuildArrayPop_mutation run)

theorem sourceRebuildWhile_treeRowDomain {before after : OwnedHeap}
    {tree children intervals reverse graph allsources stack visited : Nat} {order : Option Nat}
    {time finalTime candidate : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildTreeRowDomain before.heap tree children candidate)
    (run : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited order
      time before finalTime after) :
    SourceRebuildTreeRowDomain after.heap tree children candidate := by
  induction run with
  | done => exact domain
  | step length notEmpty pop nodeRead preRead prepare scan tail ih =>
    have poppedDomain := sourceRebuildPop_treeRowDomain storage domain pop
    have poppedStorage := maintainedStorage_array storage (rebuildArrayPop_mutation pop)
    have preparedDomain := sourceRebuildPrepare_treeRowDomain poppedStorage poppedDomain prepare
    have preparedStorage := maintainedHistory_projection poppedStorage (sourceRebuildPrepare_history poppedStorage prepare)
    have scannedDomain := sourceRebuildScan_treeRowDomain preparedStorage preparedDomain scan
    have scannedStorage := maintainedHistory_projection preparedStorage (sourceRebuildScan_history preparedStorage scan)
    exact ih scannedStorage scannedDomain

end LNF.Reducible.DfsD3
