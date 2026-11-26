module

public import LNF.Reducible.SourceDfsSnapshotFrames

public section

/-! Exact native list-valued dictionary copies: contents/absent keys/order
    follow from actual source reads and fresh allocation/store, rather than a
    correct snapshot or target payload certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def snapshotStoredEntries (heap : Heap) (address : Nat) : Int → Option Value :=
  match heap address with
  | some (.dictionary entries _) => entries
  | _ => fun _ => none

structure SnapshotDictionaryLists (heap : Heap) (address : Nat) (data : Int → Option (List Value)) (order : List Int) : Prop where
  typed : heap address = some (.dictionary (snapshotStoredEntries heap address) order)
  absent : ∀ key, snapshotStoredEntries heap address key = none ↔ data key = none
  cells : ∀ key value, snapshotStoredEntries heap address key = some value →
    ∃ cell values, value = .reference cell ∧ heap cell = some (.array values) ∧ data key = some values

@[expose] def SnapshotDictionaryLists.entries {heap : Heap} {address : Nat} {data : Int → Option (List Value)} {order : List Int}
    (_view : SnapshotDictionaryLists heap address data order) : Int → Option Value := snapshotStoredEntries heap address

theorem snapshotDictionaryLists_ofRaw {heap : Heap} {address : Nat} {entries : Int → Option Value}
    {data : Int → Option (List Value)} {order : List Int}
    (typed : heap address = some (.dictionary entries order))
    (absent : ∀ key, entries key = none ↔ data key = none)
    (cells : ∀ key value, entries key = some value →
      ∃ cell values, value = .reference cell ∧ heap cell = some (.array values) ∧ data key = some values) :
    SnapshotDictionaryLists heap address data order := by
  have stored : snapshotStoredEntries heap address = entries := by simp [snapshotStoredEntries, typed]
  exact ⟨by simpa [stored] using typed, by simpa [stored] using absent, by simpa [stored] using cells⟩

@[expose] def snapshotListDataSet (data : Int → Option (List Value)) (key : Int) (values : List Value) : Int → Option (List Value) :=
  fun current => if current = key then some values else data current

theorem snapshotDictionaryLists_existingFrame {heap after : Heap} {address : Nat}
    {data : Int → Option (List Value)} {order : List Int}
    (view : SnapshotDictionaryLists heap address data order) (frame : ExistingObjectFrame heap after) :
    SnapshotDictionaryLists after address data order := by
  apply snapshotDictionaryLists_ofRaw ((frame _ _ view.typed).trans view.typed) view.absent
  intro key value read
  obtain ⟨cell, values, reference, typed, actual⟩ := view.cells key value read
  exact ⟨cell, values, reference, (frame _ _ typed).trans typed, actual⟩

theorem snapshotDictionaryLists_store {heap after : Heap} {address cell : Nat} {key : Int} {values : List Value}
    {data : Int → Option (List Value)} {order : List Int}
    (view : SnapshotDictionaryLists heap address data order)
    (array : heap cell = some (.array values))
    (run : dictionaryWrite heap (.reference address) key (.reference cell) = some after) :
    SnapshotDictionaryLists after address (snapshotListDataSet data key values)
      (if view.entries key = none then order ++ [key] else order) := by
  apply snapshotDictionaryLists_ofRaw (dictionaryWrite_dictionary _ _ _ _ _ _ _ view.typed run)
  · intro current
    by_cases same : current = key
    · simp [same, snapshotListDataSet]
    · simpa [same, snapshotListDataSet] using view.absent current
  · intro current value read
    by_cases same : current = key
    · have reference : value = .reference cell := by simpa [same] using read.symm
      exact ⟨cell, values, reference, (dictionaryWrite_array_frame array run).trans array, by simp [snapshotListDataSet, same]⟩
    · have old : view.entries current = some value := by simpa [SnapshotDictionaryLists.entries, same] using read
      obtain ⟨oldCell, oldValues, reference, typed, actual⟩ := view.cells current value old
      exact ⟨oldCell, oldValues, reference, (dictionaryWrite_array_frame typed run).trans typed,
        by simpa [snapshotListDataSet, same] using actual⟩

theorem snapshotCopyStore_sourceData {before after : OwnedHeap} {source temporary copied : Nat} {key : Int} {value : Value}
    {family : StorageRole} {data : Int → Option (List Value)} {order : List Int}
    {targetEntries : Int → Option Value} {targetOrder : List Int}
    (sourceView : SnapshotDictionaryLists before.heap source data order)
    (targetTyped : before.heap temporary = some (.dictionary targetEntries targetOrder))
    (different : source ≠ temporary)
    (run : OwnedArrayCopyStoreRun before value (.reference temporary) key copied family after) :
    SnapshotDictionaryLists after.heap source data order := by
  apply snapshotDictionaryLists_ofRaw
    ((ownedArrayCopyStore_addressFrame sourceView.typed different run).trans sourceView.typed) sourceView.absent
  intro current entry read
  obtain ⟨cell, values, reference, typed, actual⟩ := sourceView.cells current entry read
  have separate : cell ≠ temporary := by intro same; rw [same, targetTyped] at typed; cases typed
  exact ⟨cell, values, reference, (ownedArrayCopyStore_addressFrame typed separate run).trans typed, actual⟩

theorem snapshotCopyStore_targetData {before after : OwnedHeap} {source temporary copied : Nat} {key : Int} {value : Value}
    {family : StorageRole} {sourceData oldData : Int → Option (List Value)} {sourceOrder oldOrder : List Int}
    (sourceView : SnapshotDictionaryLists before.heap source sourceData sourceOrder)
    (targetView : SnapshotDictionaryLists before.heap temporary oldData oldOrder)
    (absent : oldData key = none)
    (item : readSubscript before.heap (.reference source) (.integer key) = some value)
    (run : OwnedArrayCopyStoreRun before value (.reference temporary) key copied family after) :
    ∃ values, sourceData key = some values ∧
      SnapshotDictionaryLists after.heap temporary (snapshotListDataSet oldData key values) (oldOrder ++ [key]) := by
  have entryRead : sourceView.entries key = some value := by
    simpa [SnapshotDictionaryLists.entries, readSubscript, sourceView.typed] using item
  obtain ⟨sourceCell, sourceValues, reference, sourceTyped, dataRead⟩ := sourceView.cells key value entryRead
  cases run with
  | copy actualReference read allocate assign =>
    have same : sourceCell = _ := Value.reference.inj (reference.symm.trans actualReference)
    rw [same] at sourceTyped
    have valueEqual := Object.array.inj (Option.some.inj (read.symm.trans sourceTyped))
    subst sourceValues
    have allocatedTarget := snapshotDictionaryLists_existingFrame targetView (allocateOwned_existingObjects allocate)
    have result := snapshotDictionaryLists_store allocatedTarget (allocateOwned_new_role allocate).2 assign
    have keyAbsent := (allocatedTarget.absent key).mpr absent
    exact ⟨_, dataRead, by simpa only [SnapshotDictionaryLists.entries, keyAbsent, ite_true] using result⟩

theorem dictionaryListCopyLoop_data {before after : OwnedHeap} {source temporary : Nat} {family : Int → StorageRole}
    {keys : List Int} {sourceData oldData : Int → Option (List Value)} {sourceOrder oldOrder : List Int}
    (sourceView : SnapshotDictionaryLists before.heap source sourceData sourceOrder)
    (targetView : SnapshotDictionaryLists before.heap temporary oldData oldOrder)
    (different : source ≠ temporary) (unique : keys.Nodup)
    (absent : ∀ key, key ∈ keys → oldData key = none)
    (run : DictionaryListCopyLoop source temporary family keys before after) :
    SnapshotDictionaryLists after.heap temporary (fun key => if key ∈ keys then sourceData key else oldData key) (oldOrder ++ keys) := by
  induction run generalizing oldData oldOrder with
  | done => simpa using targetView
  | @step key keys before middle after value copied item copy tail ih =>
    obtain ⟨values, sourceValue, nextTarget⟩ := snapshotCopyStore_targetData sourceView targetView (absent key (by simp)) item copy
    have nextSource := snapshotCopyStore_sourceData sourceView targetView.typed different copy
    have noRepeat := (List.nodup_cons.mp unique).1
    have remainingAbsent : ∀ current, current ∈ keys → snapshotListDataSet oldData key values current = none := by
      intro current member
      have unequal : current ≠ key := by intro same; subst current; exact noRepeat member
      simpa [snapshotListDataSet, unequal] using absent current (List.mem_cons_of_mem key member)
    have result := ih nextSource nextTarget (List.nodup_cons.mp unique).2 remainingAbsent
    have dataEqual : (fun current => if current ∈ keys then sourceData current else snapshotListDataSet oldData key values current) =
        (fun current => if current ∈ key :: keys then sourceData current else oldData current) := by
      funext current
      by_cases same : current = key
      · subst current; simp [noRepeat, sourceValue, snapshotListDataSet]
      · by_cases member : current ∈ keys <;> simp [same, member, snapshotListDataSet]
    rw [dataEqual] at result
    simpa [List.append_assoc] using result

theorem sourceListComprehension_data {before after : OwnedHeap} {source temporary : Nat} {family : Int → StorageRole}
    {data : Int → Option (List Value)} {order : List Int}
    (view : SnapshotDictionaryLists before.heap source data order)
    (unique : order.Nodup) (complete : ∀ key, data key ≠ none → key ∈ order)
    (run : SourceListComprehensionRun source temporary family before after) :
    SnapshotDictionaryLists after.heap temporary data order := by
  cases run with
  | @build entries actualOrder allocated finalState items allocate loop =>
    have same := Object.dictionary.inj (Option.some.inj (items.symm.trans view.typed))
    have orderEqual := same.2
    subst actualOrder
    have different : source ≠ temporary := by
      intro equal
      rw [equal, allocateOwned_fresh allocate] at items
      cases items
    have sourceView := snapshotDictionaryLists_existingFrame view (allocateOwned_existingObjects allocate)
    have targetView : SnapshotDictionaryLists allocated.heap temporary (fun _ => none) [] := by
      apply snapshotDictionaryLists_ofRaw (allocateOwned_new_role allocate).2
      · intro key; simp
      · intro key value read; cases read
    have result := dictionaryListCopyLoop_data sourceView targetView different unique (fun _ _ => rfl) loop
    have dataEqual : (fun key => if key ∈ order then data key else none) = data := by
      funext key
      by_cases member : key ∈ order
      · simp [member]
      · have absent : data key = none := by
          by_cases present : data key = none
          · exact present
          · exact False.elim (member (complete key present))
        simp [member, absent]
    simpa [dataEqual] using result

end LNF.Reducible.DfsD3
