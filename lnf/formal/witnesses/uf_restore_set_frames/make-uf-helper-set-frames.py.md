from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceUfRestoreSetFrames.lean')
s='''import LNF.Reducible.SourceUfRejectPairedRollback

/-! The complete actual prepared restore helper preserves all existing native
    sets. Every write is to a natively typed array, dictionary or attribute
    object; no receiver separation or desired AFTER premise is supplied. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private def SetsFrame (before after : Heap) : Prop :=
  ∀ address values, before address = some (.set values) → after address = before address

private theorem trans {before middle after : Heap}
    (first : SetsFrame before middle) (second : SetsFrame middle after) : SetsFrame before after := by
  intro address values typed
  exact (second _ _ ((first _ _ typed).trans typed)).trans (first _ _ typed)

private theorem array_set {before after : Heap} (run : ArrayMutation before after) : SetsFrame before after := by
  intro address values typed
  cases run with
  | change read =>
    apply replaceObject_other
    intro same
    rw [same,read] at typed
    cases typed

private theorem dictionary_set {before after : Heap} (run : DictionaryMutation before after) : SetsFrame before after := by
  intro address values typed
  cases run with
  | change read =>
    apply replaceObject_other
    intro same
    rw [same,read] at typed
    cases typed

private theorem assign_set {before after : OwnedHeap} {item : Nat} {name : String} {value : Value}
    (run : ownedTreeAttributeAssign before item name value = some after) : SetsFrame before.heap after.heap := by
  intro address values typed
  have actual := ownedTreeAttributeAssign_heapRun run
  cases targetTyped : before.heap item <;> simp [treeAttributeAssign,targetTyped] at actual
  rename_i object
  cases object <;> simp at actual
  have separate : address ≠ item := by
    intro same; rw [same,targetTyped] at typed; cases typed
  exact treeAttributeAssign_other targetTyped (ownedTreeAttributeAssign_heapRun run) separate

private theorem shallow_set {before after : OwnedHeap} {target source : Nat}
    (run : SourceShallowDictionaryRestoreRun target source before after) : SetsFrame before.heap after.heap := by
  cases run with
  | restore clear update =>
    exact trans (dictionary_set (dictionaryClear_mutation clear))
      (dictionary_set (dictionaryUpdate_dictionaryMutation update))

private theorem prefix_set {before after : OwnedHeap} {self tuple : Nat}
    (run : SourceUfInsertionRestorePrefixRun self tuple before after) : SetsFrame before.heap after.heap := by
  cases run with
  | restore outerUnpack treeLocal intervalLocal reverseLocal snapshotLocal innerUnpack treeWrite intervalWrite reverseWrite =>
    exact trans (trans (assign_set treeWrite) (assign_set intervalWrite)) (assign_set reverseWrite)

private theorem rows_set {before after : OwnedHeap} {oldRows savedRows : Nat} {rows : List UfSavedRow}
    (run : SourceUfSavedRowsRestoreLoop oldRows savedRows rows before after) : SetsFrame before.heap after.heap := by
  induction run with
  | done => exact fun _ _ _ => rfl
  | next head tail ih =>
    cases head with
    | restore targetRead sourceRead slice => exact trans (array_set (arraySliceAssign_mutation slice)) ih

private theorem saved_rows_set {before after : OwnedHeap} {oldRows savedRows : Nat} {rows : List UfSavedRow}
    (run : SourceUfSavedRowsRestoreRun oldRows savedRows rows before after) : SetsFrame before.heap after.heap := by
  cases run with
  | restore iteration keys loop => exact rows_set loop

private theorem old_rows_set {before after : OwnedHeap} {target oldRows savedRows : Nat} {rows : List UfSavedRow}
    (run : SourceUfOldRowsRestoreRun target oldRows savedRows rows before after) : SetsFrame before.heap after.heap := by
  cases run with
  | restore rows dictionary => exact trans (saved_rows_set rows) (shallow_set dictionary)

private theorem interleave_set {before after : OwnedHeap} {tree : Nat} {snapshot : DfsRestoreInputs}
    (run : SourceUfDfsInterleaveRun tree snapshot before after) : SetsFrame before.heap after.heap := by
  cases run with
  | restore parentField pred rootField roots level =>
    have first := trans (shallow_set pred) (array_set (arraySliceAssign_mutation roots))
    cases level with
    | skipped => exact first
    | enabled field restore => exact trans first (shallow_set restore)

private theorem links_set {before after : OwnedHeap} {values : List Value}
    (run : SourceUfRestoreValuesLoop values before after) : SetsFrame before.heap after.heap := by
  induction run with
  | done => exact fun _ _ _ => rfl
  | next reference head tail ih =>
    cases head with
    | restore itemRead parentRead rankRead parentWrite rankWrite =>
      exact trans (trans (assign_set parentWrite) (assign_set rankWrite)) ih

private theorem forest_set {before after : OwnedHeap} {self : Nat} {outer : List Value}
    (run : SourceUfForestRestoreRun self outer before after) : SetsFrame before.heap after.heap := by
  cases run with
  | restore lpLocal forestLocal linksLocal lpWrite forestField forestRestore linksRestore =>
    cases linksRestore with
    | restore iteration loop => exact trans (trans (assign_set lpWrite) (shallow_set forestRestore)) (links_set loop)

private theorem loop_set {before after : OwnedHeap} {self : Nat} {outer : List Value}
    (run : SourceUfLoopRestoreRun self outer before after) : SetsFrame before.heap after.heap := by
  cases run with
  | restore parentLocal parentSourceLocal typeLocal typeSourceLocal countLocal countSourceLocal workLocal sizeLocal parentWrite typeWrite countWrite parentRestore typeRestore countsRestore workWrite sizeWrite =>
    exact trans (trans (trans (trans (trans (trans (trans (assign_set parentWrite)
      (assign_set typeWrite)) (assign_set countWrite)) (shallow_set parentRestore))
      (shallow_set typeRestore)) (array_set (arraySliceAssign_mutation countsRestore)))
      (assign_set workWrite)) (assign_set sizeWrite)

theorem sourceUfInsertionRestore_setFrame {before after : OwnedHeap} {self tuple address : Nat}
    {childRows intervalRows : List UfSavedRow} {values : List Value}
    (typed : before.heap address = some (.set values))
    (run : SourceUfInsertionRestoreRun self tuple childRows intervalRows before after) :
    after.heap address = before.heap address := by
  cases run with
  | restore outerUnpack treeLocal intsLocal revLocal snapLocal childLocal intervalLocal innerUnpack prefixRun childSlices childField childDictionary interleave intervalRestore reverseRestore forestRun loopRun =>
    have frame := trans (trans (trans (trans (trans (trans (trans (prefix_set prefixRun)
      (saved_rows_set childSlices)) (shallow_set childDictionary)) (interleave_set interleave))
      (old_rows_set intervalRestore)) (shallow_set reverseRestore)) (forest_set forestRun)) (loop_set loopRun)
    exact frame _ _ typed

end LNF.Reducible.DfsD3
'''
p.write_text(s)
