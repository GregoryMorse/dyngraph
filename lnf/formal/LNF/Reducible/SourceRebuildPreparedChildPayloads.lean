module

public import LNF.Reducible.SourceRebuildChildPayloadLabels

public section

/-! Actual clock, visited, iterator and private pop operations preserve the
real-label child payload invariant. Whole seed/traversal provenance is separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

private theorem domain_heapFrame {before : OwnedHeap} {after : Heap} {label : N → Int} {root : N}
    (domain : SourceRebuildChildPayloadLabelDomain before label root)
    (frame : ∀ address node, before.owners address = some (.childList node) → after address = before.heap address) :
    SourceRebuildChildPayloadLabelDomain ⟨after,before.owners⟩ label root := by
  intro address node owned
  obtain ⟨values,typed,real⟩ := domain address node owned
  exact ⟨values,(frame address node owned).trans typed,real⟩

theorem sourceRebuildVisitedInsert_childPayloadLabelDomain {before : OwnedHeap} {after : Heap}
    {label : N → Int} {root : N} {receiver value : Value}
    (domain : SourceRebuildChildPayloadLabelDomain before label root)
    (run : visitedInsert before.heap receiver value = some after) :
    SourceRebuildChildPayloadLabelDomain ⟨after,before.owners⟩ label root := by
  rcases rebuildVisitedInsert_primitive run with same | mutation
  · simpa only [same] using domain
  · intro address node owned
    obtain ⟨values,typed,real⟩ := domain address node owned
    cases mutation with
    | @change target old next actual =>
      have different : address ≠ target := by intro same; rw [same,actual] at typed; cases typed
      exact ⟨values,(replaceObject_other _ _ _ _ different).trans typed,real⟩

theorem sourceRebuildIntervalStore_childPayloadLabelDomain {before after : OwnedHeap}
    {label : N → Int} {root : N} {dictionary : Value} {node : Int} {cell : Nat} {values : List Value}
    (domain : SourceRebuildChildPayloadLabelDomain before label root)
    (run : OwnedArrayStoreRun before dictionary node cell (.intervalList node) values after) :
    SourceRebuildChildPayloadLabelDomain after label root := by
  cases run with
  | store allocate assign =>
    have allocated := sourceRebuildChildPayloadLabelDomain_allocate domain (by intro node equal; cases equal) allocate
    exact sourceRebuildChildPayloadLabelDomain_dictionaryWrite allocated assign

theorem sourceRebuildEnterClock_childPayloadLabelDomain {before after : OwnedHeap}
    {label : N → Int} {root : N} {intervals reverse visited : Nat} {node time : Int}
    (domain : SourceRebuildChildPayloadLabelDomain before label root)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    SourceRebuildChildPayloadLabelDomain after label root := by
  cases run with
  | @enter visitedHeap afterHeap intervalled cell visit interval reverseWrite =>
    have visitedDomain := sourceRebuildVisitedInsert_childPayloadLabelDomain domain visit
    have intervalDomain := sourceRebuildIntervalStore_childPayloadLabelDomain visitedDomain interval
    exact sourceRebuildChildPayloadLabelDomain_dictionaryWrite (before := intervalled) intervalDomain reverseWrite

theorem sourceRebuildPrepare_childPayloadLabelDomain {before after : OwnedHeap}
    {label : N → Int} {root : N} {intervals reverse graph allsources visited : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre prepared : Value}
    (domain : SourceRebuildChildPayloadLabelDomain before label root)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre before prepared nextTime after) :
    SourceRebuildChildPayloadLabelDomain after label root := by
  cases run with
  | fresh pending clock iterator =>
    have entered := sourceRebuildEnterClock_childPayloadLabelDomain domain clock
    cases iterator with
    | native mode source allocate =>
      exact sourceRebuildChildPayloadLabelDomain_allocate entered (by intro node equal; cases equal) allocate
    | sorted mode source keys enumeration allocate =>
      exact sourceRebuildChildPayloadLabelDomain_allocate entered (by intro node equal; cases equal) allocate
  | resume initialized => exact domain

theorem sourceRebuildForeignArraySet_childPayloadLabelDomain {before : OwnedHeap} {after : Heap}
    {label : N → Int} {root : N} {address index : Nat} {value : Value} {role : StorageRole}
    (domain : SourceRebuildChildPayloadLabelDomain before label root)
    (owned : before.owners address = some role) (foreign : role.isTree = false)
    (run : arraySet before.heap (.reference address) index value = some after) :
    SourceRebuildChildPayloadLabelDomain ⟨after,before.owners⟩ label root := by
  exact domain_heapFrame domain (fun cell node owner => arraySet_foreign_frame owned foreign run cell _ owner rfl)

theorem sourceRebuildNext_childPayloadLabelDomain {before : OwnedHeap} {after : Heap}
    {label : N → Int} {root : N} {order : Option Nat} {pre : Value} {index : Nat} {next : Option Int}
    (domain : SourceRebuildChildPayloadLabelDomain before label root)
    (cursor : ∃ address, pre = .reference address ∧ before.owners address = some (.privateStorage 11))
    (run : SourceRebuildNextRun order pre index before.heap next after) :
    SourceRebuildChildPayloadLabelDomain ⟨after,before.owners⟩ label root := by
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    obtain ⟨address,reference,owned⟩ := cursor
    rw [reference] at advance
    exact sourceRebuildForeignArraySet_childPayloadLabelDomain domain owned rfl advance
  | nativeDone => exact domain
  | sortedYield => exact domain
  | sortedDone => exact domain

theorem sourceRebuildExitClock_childPayloadLabelDomain {before after : OwnedHeap}
    {label : N → Int} {root : N} {tree children intervals reverse graph : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildChildPayloadLabelDomain before label root)
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    SourceRebuildChildPayloadLabelDomain after label root := by
  obtain ⟨clock⟩ := storage.core.clock
  cases run with
  | @exit slotted afterHeap cell lookup slot reverseWrite =>
    obtain ⟨address,reference,owned⟩ := clock.cellsOwned _ _ lookup
    rw [reference] at slot
    have slottedDomain := sourceRebuildForeignArraySet_childPayloadLabelDomain domain owned rfl slot
    exact sourceRebuildChildPayloadLabelDomain_dictionaryWrite (before := ⟨slotted,before.owners⟩) slottedDomain reverseWrite

theorem sourceRebuildPop_childPayloadLabelDomain {before : OwnedHeap} {after : Heap}
    {label : N → Int} {root : N} {stack : Nat} {value : Value}
    (domain : SourceRebuildChildPayloadLabelDomain before label root)
    (owned : before.owners stack = some (.privateStorage 2))
    (run : arrayPopLast before.heap (.reference stack) = some (value,after)) :
    SourceRebuildChildPayloadLabelDomain ⟨after,before.owners⟩ label root := by
  have actual := run
  cases typed : before.heap stack <;> simp [arrayPopLast,typed] at run
  rename_i object
  cases object <;> try simp at run
  rename_i values
  cases reversed : values.reverse <;> simp [reversed] at run
  rename_i head tail
  obtain ⟨rfl,rfl⟩ := run
  have frame := replaceOwned_roleFrame (heap := before.heap) (.array tail.reverse) owned
  exact domain_heapFrame domain (fun address node owner => frame address _ owner (by simp))

end LNF.Reducible.DfsD3
