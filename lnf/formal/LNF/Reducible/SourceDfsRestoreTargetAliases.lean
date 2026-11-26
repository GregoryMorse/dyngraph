module

public import LNF.Reducible.SourceDfsRestoreTargetData

public section

/-! Whole literal restore identity/alias observations. Root list slice updates
    its existing receiver; other existing arrays retain their CURRENT values.
    Thus full logical restoration never implies rewind of detached aliases. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceShallowRestore_arrayFrame {before after : OwnedHeap} {target source address : Nat} {values : List Value}
    (typed : before.heap address = some (.array values))
    (run : SourceShallowDictionaryRestoreRun target source before after) : after.heap address = before.heap address := by
  cases run with
  | restore clear update =>
    have first := snapshotDictionaryMutation_arrayFrame typed (dictionaryClear_mutation clear)
    exact (dictionaryUpdate_arrayFrame (first.trans typed) update).trans first

theorem sourceOptionalLevelRestore_arrayFrame {before after : OwnedHeap} {tree address : Nat} {source : Value} {values : List Value}
    (typed : before.heap address = some (.array values))
    (run : SourceOptionalLevelRestoreRun tree source before after) : after.heap address = before.heap address := by
  cases run with
  | skipped => rfl
  | enabled field restore => exact sourceShallowRestore_arrayFrame typed restore

theorem restoreSlice_otherArray {heap after : Heap} {target source address : Nat}
    (different : address ≠ target)
    (run : arraySliceAssign heap (.reference target) (.reference source) = some after) : after address = heap address := by
  cases targetTyped : heap target <;> simp [arraySliceAssign, targetTyped] at run
  rename_i object
  cases object <;> try simp at run
  cases sourceTyped : heap source <;> simp [sourceTyped] at run
  rename_i sourceObject
  cases sourceObject <;> try simp at run
  rw [← run]
  exact replaceObject_other _ _ _ _ different

theorem sourceDfsRestore_nonRootArrayAliases {before after : OwnedHeap}
    {tree children intervals reverse graph childTemporary intervalTemporary rootAddress address : Nat}
    {snapshot : DfsRestoreInputs} {currentValues : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (rootRead : readAttribute before.heap (.reference tree) "root_succ" = some (.reference rootAddress))
    (different : address ≠ rootAddress) (typed : before.heap address = some (.array currentValues))
    (run : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before after) :
    after.heap address = some (.array currentValues) := by
  obtain ⟨treeEntries, treeOrder, treeTyped⟩ := storage.core.fields.attributes
  cases run with
  | @restore childRestored parentRestored leveled intervalRestored finalState sliced parent rootChildren childField child parentField pred rootField roots level clock rev =>
    have t1 := sourceCopiedRestore_attributeFrame treeTyped child
    have t2 := sourceShallowRestore_attributeFrame (t1.trans treeTyped) pred
    have currentRoot : readAttribute parentRestored.heap (.reference tree) "root_succ" = some (.reference rootAddress) := by
      simpa only [readAttribute, t2, t1] using rootRead
    have same := Value.reference.inj (Option.some.inj (rootField.symm.trans currentRoot))
    have h1 := sourceCopiedRestore_oldArrayAliases typed child
    have h2 := sourceShallowRestore_arrayFrame (h1.trans typed) pred
    have h3 := restoreSlice_otherArray (by simpa [same] using different) roots
    have h4 := sourceOptionalLevelRestore_arrayFrame (h3.trans (h2.trans (h1.trans typed))) level
    have h5 := sourceCopiedRestore_oldArrayAliases (h4.trans (h3.trans (h2.trans (h1.trans typed)))) clock
    have h6 := sourceShallowRestore_arrayFrame (h5.trans (h4.trans (h3.trans (h2.trans (h1.trans typed))))) rev
    exact h6.trans (h5.trans (h4.trans (h3.trans (h2.trans (h1.trans typed)))))

theorem sourceDfsRestore_targetPointers {before after : OwnedHeap}
    {tree children intervals reverse graph childTemporary intervalTemporary : Nat} {snapshot : DfsRestoreInputs}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before after) :
    ∀ name, readAttribute after.heap (.reference tree) name = readAttribute before.heap (.reference tree) name := by
  obtain ⟨entries, order, typed⟩ := storage.core.fields.attributes
  have frame := sourceDfsRestore_attributeFrame typed run
  intro name
  simp only [readAttribute, frame]

end LNF.Reducible.DfsD3
