module

public import LNF.Reducible.SourceDfsSnapshotDeletionRestore

public section

/-! Actual graph receiver reads derive the roles excluded from saved snapshot
    payloads. Both successor and predecessor dictionaries may use the same
    logical graph roles; no separation of their set cells is assumed here. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem graphRegistry_otherStore {before : OwnedHeap} {after : Heap} {dictionary target cell : Nat}
    {key : Int} {values : List Value}
    (registry : GraphCellRegistry before dictionary)
    (owned : before.owners cell = some graphSuccessorRole)
    (setRead : before.heap cell = some (.set values))
    (run : dictionaryWrite before.heap (.reference target) key (.reference cell) = some after) :
    GraphCellRegistry ⟨after, before.owners⟩ dictionary := by
  by_cases same : dictionary = target
  · subst dictionary
    exact graphRegistry_store registry owned setRead run
  · obtain ⟨entries, order, typed⟩ := registry.typed
    obtain ⟨targetEntries, targetOrder, targetTyped⟩ := dictionaryWrite_beforeType run
    have frame := dictionaryWrite_addressFrame run same
    refine ⟨registry.owned, ⟨entries, order, frame.trans typed⟩, ?_⟩
    intro current value read
    have original : readSubscript before.heap (.reference dictionary) (.integer current) = some value := by
      simpa only [readSubscript, frame] using read
    obtain ⟨address, contents, reference, cellOwned, actual⟩ := registry.cells current value original
    have separate : address ≠ target := by
      intro equal
      rw [equal, targetTyped] at actual
      cases actual
    exact ⟨address, contents, reference, cellOwned, (dictionaryWrite_addressFrame run separate).trans actual⟩

theorem graphRegistry_otherDelete {before : OwnedHeap} {after : Heap} {dictionary target : Nat} {key : Int}
    (registry : GraphCellRegistry before dictionary)
    (run : dictionaryDelete before.heap (.reference target) key = some after) :
    GraphCellRegistry ⟨after, before.owners⟩ dictionary := by
  by_cases same : dictionary = target
  · subst dictionary
    exact graphRegistry_delete registry run
  · obtain ⟨entries, order, typed⟩ := registry.typed
    obtain ⟨targetEntries, targetOrder, targetTyped⟩ := dictionaryDelete_beforeType run
    have result := dictionaryDelete_result targetTyped run
    have frame : after dictionary = before.heap dictionary := by
      rw [result]
      exact replaceObject_other _ _ _ _ same
    refine ⟨registry.owned, ⟨entries, order, frame.trans typed⟩, ?_⟩
    intro current value read
    have original : readSubscript before.heap (.reference dictionary) (.integer current) = some value := by
      simpa only [readSubscript, frame] using read
    obtain ⟨address, contents, reference, cellOwned, actual⟩ := registry.cells current value original
    have separate : address ≠ target := by
      intro equal
      rw [equal, targetTyped] at actual
      cases actual
    refine ⟨address, contents, reference, cellOwned, ?_⟩
    rw [result]
    exact (replaceObject_other _ _ _ _ separate).trans actual

theorem sourceGraphCellStore_snapshotFrame {before after : OwnedHeap} {dictionary cell : Nat} {key : Int} {values : List Value}
    (live : StorageLive before) (registry : GraphCellRegistry before dictionary)
    (run : SourceGraphCellStoreRun dictionary key cell values before after) : SnapshotPayloadFrame before after := by
  cases run with
  | store allocate assign =>
    have first := snapshotPayloadFrame_allocate live allocate
    have owner := (allocateOwned_old_frame live registry.owned allocate).2.trans registry.owned
    exact snapshotPayloadFrame_trans first (snapshotDictionaryWrite_frame owner (by simp [SnapshotPayloadRegion, graphDictionaryRole]) assign)

theorem sourceGraphCellStore_otherRegistry {before after : OwnedHeap} {dictionary target cell : Nat} {key : Int} {values : List Value}
    (live : StorageLive before) (registry : GraphCellRegistry before dictionary)
    (run : SourceGraphCellStoreRun target key cell values before after) : GraphCellRegistry after dictionary := by
  cases run with
  | store allocate assign =>
    exact graphRegistry_otherStore (graphRegistry_allocate live registry allocate)
      (allocateOwned_new_role allocate).1 (allocateOwned_new_role allocate).2 assign

theorem sourceGraphMutation_snapshotFrame {before after : OwnedHeap} {dictionary : Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before dictionary)
    (run : SourceGraphMutationRun dictionary before after) : SnapshotPayloadFrame before after := by
  cases run with
  | successor lookup call =>
    obtain ⟨address, values, reference, owned, typed⟩ := registry.cells _ _ lookup
    rw [reference] at call
    exact snapshotNativeSet_frame owned (by simp [SnapshotPayloadRegion, graphSuccessorRole]) call
  | freshEmpty store => exact sourceGraphCellStore_snapshotFrame live registry store
  | deleteKey call =>
    obtain ⟨entries, order, typed⟩ := registry.typed
    exact snapshotPayloadFrame_role (dictionaryDelete_roleFrame typed registry.owned call)
      (by simp [SnapshotPayloadRegion, graphDictionaryRole])

theorem sourceGraphMutation_otherRegistry {before after : OwnedHeap} {dictionary target : Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before dictionary)
    (run : SourceGraphMutationRun target before after) : GraphCellRegistry after dictionary := by
  cases run with
  | successor lookup call =>
    rcases sourceNativeGraphSetRun_primitive call with same | mutation
    · rw [same]
      exact registry
    · exact graphRegistry_set registry mutation
  | freshEmpty store => exact sourceGraphCellStore_otherRegistry live registry store
  | deleteKey call => exact graphRegistry_otherDelete registry call

theorem sourceGraphMutation_snapshotContents {before after : OwnedHeap} {dictionary : Nat}
    {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (live : StorageLive before) (registry : GraphCellRegistry before dictionary)
    (saved : SnapshotSavedMemory before snapshot) (contents : DfsSnapshotContents before.heap snapshot data)
    (run : SourceGraphMutationRun dictionary before after) :
    DfsSnapshotContents after.heap snapshot data ∧ SnapshotSavedMemory after snapshot := by
  have frame := sourceGraphMutation_snapshotFrame live registry run
  exact ⟨snapshotContents_payloadFrame saved contents frame, snapshotSavedMemory_payloadFrame saved frame⟩

end LNF.Reducible.DfsD3
