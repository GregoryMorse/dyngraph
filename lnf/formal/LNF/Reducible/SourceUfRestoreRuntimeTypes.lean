module

public import LNF.Reducible.SourceUfFallbackRestoreEntry

public section

/-! A successfully executed old-row block supplies its own target dictionary
shape. Invert the actual clear after its array-only slice loop. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem array_dictionary_before {before after : Heap} {address : Nat}
    {entries : Int → Option Value} {order : List Int}
    (run : ArrayMutation before after)
    (typed : after address = some (.dictionary entries order)) :
    before address = some (.dictionary entries order) := by
  cases run with
  | @change changed old new read =>
    have different : address ≠ changed := by
      intro same
      subst address
      simp only [replaceObject_at] at typed
      cases typed
    exact (replaceObject_other before changed address (.array new) different).symm.trans typed

private theorem loop_dictionary_before {before after : OwnedHeap} {oldRows savedRows address : Nat}
    {rows : List UfSavedRow} {entries : Int → Option Value} {order : List Int}
    (run : SourceUfSavedRowsRestoreLoop oldRows savedRows rows before after)
    (typed : after.heap address = some (.dictionary entries order)) :
    before.heap address = some (.dictionary entries order) := by
  induction run with
  | done => exact typed
  | next head tail ih =>
    have middle := ih typed
    cases head with
    | restore targetRead sourceRead slice =>
      exact array_dictionary_before (arraySliceAssign_mutation slice) middle

private theorem clear_dictionary_before {heap after : Heap} {target : Nat}
    (run : dictionaryClear heap (.reference target) = some after) :
    ∃ entries order, heap target = some (.dictionary entries order) := by
  cases typed : heap target <;> simp [dictionaryClear,typed] at run
  rename_i object
  cases object <;> simp at run
  exact ⟨_,_,rfl⟩

theorem sourceUfOldRowsRestore_entryDictionary {before after : OwnedHeap}
    {target oldRows savedRows : Nat} {rows : List UfSavedRow}
    (run : SourceUfOldRowsRestoreRun target oldRows savedRows rows before after) :
    ∃ entries order, before.heap target = some (.dictionary entries order) := by
  cases run with
  | restore rowsRun dictionaryRun =>
    cases dictionaryRun with
    | restore clear update =>
      obtain ⟨entries,order,typed⟩ := clear_dictionary_before clear
      cases rowsRun with
      | restore iteration keys loop =>
        exact ⟨entries,order,loop_dictionary_before loop typed⟩

end LNF.Reducible.DfsD3
