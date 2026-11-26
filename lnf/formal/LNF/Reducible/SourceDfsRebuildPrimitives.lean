module

public import LNF.Reducible.SourceDfsGraphMethodOuter

public section

/-! Rebuild visited/pop/tuple-push and literal pre/post clock operations.
    Tuple payloads use the logical immutable two-slot array erasure; source
    tuples are never modified. No allocator/ABI/physical iterator claim. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem rebuildVisitedInsert_primitive {heap after : Heap} {receiver value : Value}
    (run : visitedInsert heap receiver value = some after) : after = heap ∨ SetMutation heap after := by
  cases receiver <;> simp [visitedInsert] at run
  rename_i address
  cases typed : heap address <;> simp [typed] at run
  rename_i object
  cases object <;> simp at run
  rename_i values
  by_cases present : value ∈ values
  · simp [present] at run
    exact Or.inl run.symm
  · simp [present] at run
    rw [← run]
    exact Or.inr (.change typed)

theorem rebuildVisitedInsert_history {before : OwnedHeap} {after : Heap} {receiver value : Value}
    {tree children intervals reverse graph : Nat}
    (run : visitedInsert before.heap receiver value = some after) :
    MaintainedBackendHistory tree children intervals reverse graph before ⟨after, before.owners⟩ := by
  rcases rebuildVisitedInsert_primitive run with same | mutation
  · rw [same]; exact .done _
  · exact .set mutation (.done _)

theorem rebuildArrayPop_mutation {heap after : Heap} {receiver value : Value}
    (run : arrayPopLast heap receiver = some (value, after)) : ArrayMutation heap after := by
  cases receiver <;> simp [arrayPopLast] at run
  rename_i address
  cases typed : heap address <;> simp [typed] at run
  rename_i object
  cases object <;> simp at run
  rename_i values
  cases reversed : values.reverse <;> simp [reversed] at run
  obtain ⟨rfl, rfl⟩ := run
  exact .change typed

inductive SourceRebuildTuplePushRun (stack : Nat) (node : Int) (pre : Value) (before : OwnedHeap) : OwnedHeap → Prop where
  | push {allocated : OwnedHeap} {after : Heap} {tuple : Nat}
      (allocate : allocateOwned before tuple (.privateStorage 12) (.array [.integer node, pre]) = some allocated)
      (append : arrayAppend allocated.heap (.reference stack) (.reference tuple) = some after) :
      SourceRebuildTuplePushRun stack node pre before ⟨after, allocated.owners⟩

theorem sourceRebuildTuplePush_history {before after : OwnedHeap} {tree children intervals reverse graph stack : Nat}
    {node : Int} {pre : Value} (run : SourceRebuildTuplePushRun stack node pre before after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | push allocate append => exact .allocate allocate (.array (arrayAppend_mutation _ _ _ _ append) (.done _))

inductive SourceRebuildEnterClockRun (intervals reverse visited : Nat) (node time : Int)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | enter {visitedHeap afterHeap : Heap} {intervalled : OwnedHeap} {cell : Nat}
      (visit : visitedInsert before.heap (.reference visited) (.integer node) = some visitedHeap)
      (interval : OwnedArrayStoreRun ⟨visitedHeap, before.owners⟩ (.reference intervals) node cell
        (.intervalList node) [.integer time, .none] intervalled)
      (reverseWrite : dictionaryWrite intervalled.heap (.reference reverse) time (.integer node) = some afterHeap) :
      SourceRebuildEnterClockRun intervals reverse visited node time before ⟨afterHeap, intervalled.owners⟩

theorem sourceRebuildEnterClock_history {before after : OwnedHeap} {tree children intervals reverse graph visited : Nat}
    {node time : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | enter visit interval reverseWrite =>
    have visits := rebuildVisitedInsert_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) visit
    have next := maintainedStorage_intervalStore (maintainedHistory_projection storage visits) interval
    exact maintainedBackendHistory_trans visits (.intervalStore interval (sourceReverseWrite_history next reverseWrite))

inductive SourceRebuildExitClockRun (intervals reverse : Nat) (node time : Int)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | exit {slotted after : Heap} {cell : Value}
      (lookup : readSubscript before.heap (.reference intervals) (.integer node) = some cell)
      (slot : arraySet before.heap cell 1 (.integer time) = some slotted)
      (reverseWrite : dictionaryWrite slotted (.reference reverse) time (.integer node) = some after) :
      SourceRebuildExitClockRun intervals reverse node time before ⟨after, before.owners⟩

theorem sourceRebuildExitClock_history {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    {node time : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | exit lookup slot reverseWrite =>
    have mutation := arraySet_mutation slot
    exact .array mutation (sourceReverseWrite_history (maintainedStorage_array storage mutation) reverseWrite)

end LNF.Reducible.DfsD3
