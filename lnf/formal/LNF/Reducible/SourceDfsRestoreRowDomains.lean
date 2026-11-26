module

public import LNF.Reducible.SourceDfsRestoreTargetData

public section

/-! Actual restore key domains and present row references derive from captured
native list-dictionary contents. Saved-source validity is ordinary BEFORE data;
protection across an intervening caller and its chronological embedding remain
separate. Target row addresses may change; no unchanged AFTER state is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem dictionaryLists_present {heap : Heap} {address : Nat}
    {data : Int → Option (List Value)} {order : List Int}
    (view : SnapshotDictionaryLists heap address data order) (key : Int) :
    readSubscript heap (.reference address) (.integer key) ≠ none ↔ data key ≠ none := by
  simpa only [readSubscript, view.typed] using not_congr (view.absent key)

private theorem dictionaryLists_reference {heap : Heap} {address : Nat}
    {data : Int → Option (List Value)} {order : List Int}
    (view : SnapshotDictionaryLists heap address data order) {key : Int}
    (present : data key ≠ none) :
    ∃ cell values, readSubscript heap (.reference address) (.integer key) = some (.reference cell) ∧
      heap cell = some (.array values) ∧ data key = some values := by
  have nonempty :=  (dictionaryLists_present view key).mpr present
  cases lookup : snapshotStoredEntries heap address key with
  | none => exact False.elim (nonempty (by simp [readSubscript, view.typed, lookup]))
  | some value =>
    obtain ⟨cell, values, reference, typed, actual⟩ := view.cells key value lookup
    exact ⟨cell, values, by simp [readSubscript, view.typed, lookup, reference], typed, actual⟩

theorem sourceDfsRestore_rowKeyDomain {before after : OwnedHeap}
    {tree children intervals reverse graph childTemporary intervalTemporary : Nat}
    {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (saved : SnapshotSavedMemory before snapshot) (contents : DfsSnapshotContents before.heap snapshot data)
    (childUnique : data.childOrder.Nodup) (childComplete : ∀ key, data.children key ≠ none → key ∈ data.childOrder)
    (intervalUnique : data.intervalOrder.Nodup) (intervalComplete : ∀ key, data.intervals key ≠ none → key ∈ data.intervalOrder)
    (mode : SnapshotDepthMode before.heap tree data.level)
    (run : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before after) :
    ∀ key : Int,
      (readSubscript after.heap (.reference children) (.integer key) ≠ none ↔ data.children key ≠ none) ∧
      (readSubscript after.heap (.reference intervals) (.integer key) ≠ none ↔ data.intervals key ≠ none) := by
  have reads := (sourceDfsRestore_targetData storage saved contents childUnique childComplete
    intervalUnique intervalComplete mode run).1
  exact fun key => ⟨dictionaryLists_present reads.childrenData key,
    dictionaryLists_present reads.intervalData key⟩

theorem sourceDfsRestore_rowReferences {before after : OwnedHeap}
    {tree children intervals reverse graph childTemporary intervalTemporary : Nat}
    {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (saved : SnapshotSavedMemory before snapshot) (contents : DfsSnapshotContents before.heap snapshot data)
    (childUnique : data.childOrder.Nodup) (childComplete : ∀ key, data.children key ≠ none → key ∈ data.childOrder)
    (intervalUnique : data.intervalOrder.Nodup) (intervalComplete : ∀ key, data.intervals key ≠ none → key ∈ data.intervalOrder)
    (mode : SnapshotDepthMode before.heap tree data.level)
    (run : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before after) :
    (∀ key, data.children key ≠ none → ∃ cell values,
      readSubscript after.heap (.reference children) (.integer key) = some (.reference cell) ∧
      after.heap cell = some (.array values) ∧ data.children key = some values) ∧
    (∀ key, data.intervals key ≠ none → ∃ cell values,
      readSubscript after.heap (.reference intervals) (.integer key) = some (.reference cell) ∧
      after.heap cell = some (.array values) ∧ data.intervals key = some values) := by
  have reads := (sourceDfsRestore_targetData storage saved contents childUnique childComplete
    intervalUnique intervalComplete mode run).1
  exact ⟨fun _ present => dictionaryLists_reference reads.childrenData present,
    fun _ present => dictionaryLists_reference reads.intervalData present⟩

end LNF.Reducible.DfsD3
