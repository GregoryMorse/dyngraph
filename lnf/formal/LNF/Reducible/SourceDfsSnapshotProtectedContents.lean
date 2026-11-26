module

public import LNF.Reducible.SourceDfsSnapshotSavedMemory

public section

/-! Derived saved-object roles transport precise snapshot payloads through
    proved private frames. Complete restore supplies its OWN actual frame.
    Probe data protection is not inferred from generic ownership transport. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem snapshotDictionaryLists_privateFrame {before after : OwnedHeap} {dictionary dictionaryToken cellToken : Nat}
    {data : Int → Option (List Value)} {order : List Int}
    (view : SnapshotDictionaryLists before.heap dictionary data order)
    (owned : before.owners dictionary = some (.privateStorage dictionaryToken))
    (registry : ArrayCellRegistry before dictionary (fun _ => .privateStorage cellToken))
    (frame : PrivateStorageFrame before after) : SnapshotDictionaryLists after.heap dictionary data order := by
  have dictionaryFrame := frame _ _ owned
  apply snapshotDictionaryLists_ofRaw (dictionaryFrame.1.trans view.typed) view.absent
  intro key value read
  obtain ⟨cell, values, reference, array, actual⟩ := view.cells key value read
  have sourceRead : readSubscript before.heap (.reference dictionary) (.integer key) = some value := by
    simpa [readSubscript, view.typed] using read
  obtain ⟨ownedCell, ownedValues, ownedReference, cellOwned, cellArray⟩ := registry.cells key value sourceRead
  have same : cell = ownedCell := Value.reference.inj (reference.symm.trans ownedReference)
  rw [← same] at cellOwned
  exact ⟨cell, values, reference, (frame _ _ cellOwned).1.trans array, actual⟩

theorem snapshotLevelContents_privateFrame {before after : OwnedHeap} {value : Value}
    {level : Option ((Int → Option Value) × List Int)}
    (contents : SnapshotLevelContents before.heap value level) (owned : SnapshotLevelOwned before.owners value)
    (frame : PrivateStorageFrame before after) : SnapshotLevelContents after.heap value level := by
  cases level with
  | none => exact contents
  | some payload =>
    cases payload with
    | mk entries order =>
      obtain ⟨address, reference, typed⟩ := contents
      rw [reference] at owned
      exact ⟨address, reference, (frame _ 30 owned).1.trans typed⟩

theorem snapshotContents_privateFrame {before after : OwnedHeap} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (saved : SnapshotSavedMemory before snapshot) (contents : DfsSnapshotContents before.heap snapshot data)
    (frame : PrivateStorageFrame before after) : DfsSnapshotContents after.heap snapshot data :=
  ⟨snapshotDictionaryLists_privateFrame contents.children saved.childrenOwned saved.childCells frame,
    (frame _ 30 saved.parentsOwned).1.trans contents.parents,
    (frame _ 31 saved.rootsOwned).1.trans contents.roots,
    snapshotLevelContents_privateFrame contents.level saved.levelOwned frame,
    snapshotDictionaryLists_privateFrame contents.intervals saved.intervalsOwned saved.intervalCells frame,
    (frame _ 30 saved.reverseOwned).1.trans contents.reverse⟩

theorem sourceDfsRestore_snapshotContents {before after : OwnedHeap}
    {tree children intervals reverse graph childTemporary intervalTemporary : Nat} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (saved : SnapshotSavedMemory before snapshot) (contents : DfsSnapshotContents before.heap snapshot data)
    (run : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before after) :
    DfsSnapshotContents after.heap snapshot data ∧ SnapshotSavedMemory after snapshot := by
  have frame := sourceDfsRestore_privateFrame storage run
  exact ⟨snapshotContents_privateFrame saved contents frame, snapshotSavedMemory_privateFrame saved frame⟩

theorem snapshotReceiver_separate {owners : StorageOwners} {source target : Nat} {token : Nat} {role : StorageRole}
    (saved : owners source = some (.privateStorage token)) (targetOwned : owners target = some role)
    (nonPrivate : ∀ index, .privateStorage index ≠ role) : source ≠ target := by
  intro same
  rw [same, targetOwned] at saved
  exact nonPrivate token (Option.some.inj saved).symm

theorem snapshotChildren_separate {before : OwnedHeap} {tree children intervals reverse graph : Nat} {snapshot : DfsRestoreInputs}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph) (saved : SnapshotSavedMemory before snapshot) :
    snapshot.children ≠ children := snapshotReceiver_separate saved.childrenOwned
      (childRegistry_dictionaryOwned storage.core.children) (by intro index; simp)

theorem snapshotIntervals_separate {before : OwnedHeap} {tree children intervals reverse graph : Nat} {snapshot : DfsRestoreInputs}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph) (saved : SnapshotSavedMemory before snapshot) :
    snapshot.intervals ≠ intervals := by
  obtain ⟨clock⟩ := storage.core.clock
  have targetOwned : before.owners intervals = some .intervalDictionary := by
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    simpa [same] using clock.intervalOwned
  exact snapshotReceiver_separate saved.intervalsOwned targetOwned (by intro index; simp)

end LNF.Reducible.DfsD3
