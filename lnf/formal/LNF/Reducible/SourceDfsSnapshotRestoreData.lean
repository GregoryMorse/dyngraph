module

public import LNF.Reducible.SourceDfsSnapshotRun

public section

/-! Restore value/order correspondence and exact alias behavior. Snapshot
    contents here are ordinary reads BEFORE restore; protecting them through
    actual probes/rejection directions remains the explicit caller gap. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem snapshotDictionaryMutation_arrayFrame {heap after : Heap} {address : Nat} {values : List Value}
    (typed : heap address = some (.array values)) (run : DictionaryMutation heap after) : after address = heap address := by
  cases run with
  | @change target entries next order nextOrder dictionary =>
    apply replaceObject_other
    intro equal
    rw [equal, dictionary] at typed
    cases typed

theorem snapshotDictionaryClear_beforeType {heap after : Heap} {target : Nat}
    (run : dictionaryClear heap (.reference target) = some after) :
    ∃ entries order, heap target = some (.dictionary entries order) := by
  cases typed : heap target <;> simp [dictionaryClear, typed] at run
  rename_i object
  cases object <;> try simp at run
  exact ⟨_, _, rfl⟩

theorem snapshotDictionaryLists_afterDictionaryReplace {heap : Heap} {source target : Nat}
    {entries next : Int → Option Value} {order nextOrder : List Int}
    {data : Int → Option (List Value)} {keys : List Int}
    (view : SnapshotDictionaryLists heap source data keys)
    (targetTyped : heap target = some (.dictionary entries order)) (different : source ≠ target) :
    SnapshotDictionaryLists (replaceObject heap target (.dictionary next nextOrder)) source data keys := by
  apply snapshotDictionaryLists_ofRaw ((replaceObject_other _ _ _ _ different).trans view.typed) view.absent
  intro key value read
  obtain ⟨cell, values, reference, typed, actual⟩ := view.cells key value read
  have separate : cell ≠ target := by intro same; rw [same, targetTyped] at typed; cases typed
  exact ⟨cell, values, reference, (replaceObject_other _ _ _ _ separate).trans typed, actual⟩

theorem sourceCopiedRestore_data {before after : OwnedHeap} {target source temporary : Nat} {family : Int → StorageRole}
    {data : Int → Option (List Value)} {order : List Int}
    (view : SnapshotDictionaryLists before.heap source data order) (different : source ≠ target)
    (unique : order.Nodup) (complete : ∀ key, data key ≠ none → key ∈ order)
    (run : SourceCopiedDictionaryRestoreRun target source temporary family before after) :
    SnapshotDictionaryLists after.heap target data order := by
  cases run with
  | @restore cleared copied afterHeap clear copy update =>
    obtain ⟨entries, keys, typed⟩ := snapshotDictionaryClear_beforeType clear
    have clearResult := dictionaryClear_result typed clear
    have sourceView := snapshotDictionaryLists_afterDictionaryReplace (next := fun _ => none) (nextOrder := []) view typed different
    rw [← clearResult] at sourceView
    have copiedView := sourceListComprehension_data sourceView unique complete copy
    have clearTyped : cleared target = some (.dictionary (fun _ => none) []) := by
      rw [clearResult]; exact replaceObject_at _ _ _
    have currentTarget := (sourceListComprehension_existingFrame copy _ _ clearTyped).trans clearTyped
    have targetData := dictionaryUpdate_empty currentTarget copiedView.typed update
    apply snapshotDictionaryLists_ofRaw targetData copiedView.absent
    intro key value read
    obtain ⟨cell, values, reference, array, actual⟩ := copiedView.cells key value read
    exact ⟨cell, values, reference, (dictionaryUpdate_arrayFrame array update).trans array, actual⟩

theorem sourceShallowRestore_data {before after : OwnedHeap} {target source : Nat}
    {entries : Int → Option Value} {order : List Int}
    (sourceTyped : before.heap source = some (.dictionary entries order)) (different : source ≠ target)
    (run : SourceShallowDictionaryRestoreRun target source before after) :
    after.heap target = some (.dictionary entries order) := by
  cases run with
  | restore clear update =>
    obtain ⟨old, keys, targetTyped⟩ := snapshotDictionaryClear_beforeType clear
    have clearResult := dictionaryClear_result targetTyped clear
    have sourceCurrent := (replaceObject_other before.heap target source (.dictionary (fun _ => none) []) different).trans sourceTyped
    rw [← clearResult] at sourceCurrent
    have targetCurrent := replaceObject_at before.heap target (.dictionary (fun _ => none) [])
    rw [← clearResult] at targetCurrent
    exact dictionaryUpdate_empty targetCurrent sourceCurrent update

theorem snapshotRootSlice_data {heap after : Heap} {target source : Nat} {values : List Value}
    (sourceTyped : heap source = some (.array values))
    (run : arraySliceAssign heap (.reference target) (.reference source) = some after) :
    after target = some (.array values) := by
  cases typed : heap target <;> simp [arraySliceAssign, typed, sourceTyped] at run
  rename_i object
  cases object <;> simp at run
  cases run
  exact replaceObject_at _ _ _

theorem sourceCopiedRestore_oldArrayAliases {before after : OwnedHeap} {target source temporary address : Nat}
    {family : Int → StorageRole} {values : List Value} (typed : before.heap address = some (.array values))
    (run : SourceCopiedDictionaryRestoreRun target source temporary family before after) : after.heap address = before.heap address := by
  cases run with
  | restore clear copy update =>
    have first := snapshotDictionaryMutation_arrayFrame typed (dictionaryClear_mutation clear)
    have second := sourceListComprehension_existingFrame copy _ _ (first.trans typed)
    have third := dictionaryUpdate_arrayFrame (second.trans (first.trans typed)) update
    exact third.trans (second.trans first)

theorem sourceCopiedRestore_aliasContents {before after : OwnedHeap} {target source temporary aliasAddress : Nat}
    {family : Int → StorageRole} {data : Int → Option (List Value)} {order : List Int} {probeValues : List Value}
    (snapshot : SnapshotDictionaryLists before.heap source data order) (different : source ≠ target)
    (unique : order.Nodup) (complete : ∀ key, data key ≠ none → key ∈ order)
    (aliasRead : before.heap aliasAddress = some (.array probeValues))
    (run : SourceCopiedDictionaryRestoreRun target source temporary family before after) :
    SnapshotDictionaryLists after.heap target data order ∧ after.heap aliasAddress = some (.array probeValues) :=
  ⟨sourceCopiedRestore_data snapshot different unique complete run, (sourceCopiedRestore_oldArrayAliases aliasRead run).trans aliasRead⟩

theorem ownedArrayCopyStore_freshCell {before after : OwnedHeap} {source target : Value} {key : Int} {cell : Nat} {role : StorageRole}
    (run : OwnedArrayCopyStoreRun before source target key cell role after) : before.heap cell = none := by
  cases run with
  | copy reference read allocate assign => exact allocateOwned_fresh allocate

end LNF.Reducible.DfsD3
