module

public import LNF.Reducible.SourceUfDfsRegistrationMemory

public section

/-! Actual fresh graph-set stores protect captured snapshot tokens. Graph
    dictionaries themselves have private role5 and change; no universal private
    frame is asserted. The two stores follow UF add_node source order. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem ufInsertionSavedMemory_payloadFrame {before after : OwnedHeap} {saved : UfInsertionSaved}
    (memory : UfInsertionSavedMemory before saved)
    (frame : SnapshotPayloadFrame before after) : UfInsertionSavedMemory after saved :=
  ⟨snapshotSavedMemory_payloadFrame memory.dfs frame,
    (frame _ _ memory.childRowsOwned (by change _ ∈ [7,30,31,32,33,34]; decide)).2.trans memory.childRowsOwned,
    (frame _ _ memory.intervalRowsOwned (by change _ ∈ [7,30,31,32,33,34]; decide)).2.trans memory.intervalRowsOwned⟩

theorem sourceUfGraphCellStore_snapshotFrame {before after : OwnedHeap} {dictionary cell : Nat}
    {key : Int} {values : List Value}
    (live : StorageLive before) (owned : before.owners dictionary = some graphDictionaryRole)
    (run : SourceGraphCellStoreRun dictionary key cell values before after) :
    SnapshotPayloadFrame before after := by
  cases run with
  | store allocate assign =>
    have first := snapshotPayloadFrame_allocate live allocate
    have current := (allocateOwned_old_frame live owned allocate).2.trans owned
    exact snapshotPayloadFrame_trans first (snapshotDictionaryWrite_frame current
      (by simp [SnapshotPayloadRegion, graphDictionaryRole]) assign)

theorem sourceUfGraphRegister_savedMemoryFrame {before after : OwnedHeap} {dictionary cell : Nat}
    {key : Int} {values : List Value} {saved : UfInsertionSaved}
    (live : StorageLive before) (owned : before.owners dictionary = some graphDictionaryRole)
    (memory : UfInsertionSavedMemory before saved)
    (run : SourceGraphCellStoreRun dictionary key cell values before after) : UfInsertionSavedMemory after saved :=
  ufInsertionSavedMemory_payloadFrame memory (sourceUfGraphCellStore_snapshotFrame live owned run)

theorem sourceGraphCellStore_liveOwners {before after : OwnedHeap} {dictionary cell : Nat}
    {key : Int} {values : List Value} (live : StorageLive before)
    (run : SourceGraphCellStoreRun dictionary key cell values before after) :
    StorageLive after ∧ ∀ address role, before.owners address = some role → after.owners address = some role := by
  cases run with
  | store allocate assign =>
    exact ⟨dictionaryWrite_storageLive (allocateOwned_live live allocate) assign,
      fun address role owned => (allocateOwned_old_frame live owned allocate).2.trans owned⟩

theorem sourceUfGraphRegister_twoStoresSavedMemory {before middle after : OwnedHeap}
    {successors predecessors successorCell predecessorCell : Nat} {node : Int} {saved : UfInsertionSaved}
    (live : StorageLive before)
    (successorsOwned : before.owners successors = some graphDictionaryRole)
    (predecessorsOwned : before.owners predecessors = some graphDictionaryRole)
    (memory : UfInsertionSavedMemory before saved)
    (successor : SourceGraphCellStoreRun successors node successorCell [] before middle)
    (predecessor : SourceGraphCellStoreRun predecessors node predecessorCell [] middle after) :
    UfInsertionSavedMemory after saved := by
  have current := sourceGraphCellStore_liveOwners live successor
  exact sourceUfGraphRegister_savedMemoryFrame current.1 (current.2 _ _ predecessorsOwned)
    (sourceUfGraphRegister_savedMemoryFrame live successorsOwned memory successor) predecessor

end LNF.Reducible.DfsD3
