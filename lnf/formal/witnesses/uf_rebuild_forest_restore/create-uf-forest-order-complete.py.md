from pathlib import Path
Path('lnf/formal/LNF/Reducible/SourceUfForestOrderComplete.lean').write_text('''import LNF.Reducible.SourceUfSweepForestItems

/-! Every populated forest key is enumerated by the actual dictionary order.
    Derived from empty construction and actual ordered insertions, including
    repeated keys; transported through the complete sweep. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem write_complete {entries : Int → Option Value} {order : List Int} {key : Int} {value : Value}
    (complete : ∀ index, entries index ≠ none → index ∈ order) :
    ∀ index, (if index = key then some value else entries index) ≠ none →
      index ∈ (if entries key = none then order ++ [key] else order) := by
  intro index present
  by_cases same : index = key
  · subst index
    by_cases fresh : entries key = none
    · simp [fresh]
    · simpa [fresh] using complete key fresh
  · have old : entries index ≠ none := by simpa [same] using present
    by_cases fresh : entries key = none
    · simp [fresh,complete index old]
    · simpa [fresh] using complete index old

private theorem init_complete {before after : OwnedHeap} {self : Nat} {keys : List Int}
    (run : SourceOfflineDsuInitItemsRun self keys before after) :
    ∀ {forest : Nat} {entries : Int → Option Value} {order : List Int},
      readAttribute before.heap (.reference self) "djs_forest" = some (.reference forest) →
      before.heap forest = some (.dictionary entries order) →
      (∀ key, entries key ≠ none → key ∈ order) →
      ∃ finalEntries finalOrder, after.heap forest = some (.dictionary finalEntries finalOrder) ∧
        ∀ key, finalEntries key ≠ none → key ∈ finalOrder := by
  induction run with
  | done =>
    intro forest entries order field typed complete
    exact ⟨entries,order,typed,complete⟩
  | @next key rest item forestAddress before made after written makeItem forestRead write tail ih =>
    intro forest entries order field typed complete
    have frame := sourceOfflineDsuItemRun_existingFrame makeItem
    obtain ⟨selfEntries,selfOrder,selfTyped⟩ := ufReadAttribute_beforeType field
    have fieldMade := (existingObjects_attribute frame selfTyped "djs_forest").trans field
    have forestEqual : forestAddress = forest := by
      simpa [sourceOfflineDsuForest,fieldMade] using forestRead.symm
    subst forestAddress
    have madeTyped := (frame _ _ typed).trans typed
    have writtenTyped := dictionaryWrite_dictionary _ _ _ _ _ _ _ madeTyped write
    have nextField := (dictionaryWrite_attribute_read _ _ _ _ _ _ _ write).trans fieldMade
    exact ih nextField writtenTyped (write_complete complete)

theorem sourceOfflineDsuConstructor_forestOrderComplete {before after : OwnedHeap}
    {self forest : Nat} {keys : List Int}
    (run : SourceOfflineDsuConstructorRun self forest keys before after) :
    ∃ entries order, after.heap forest = some (.dictionary entries order) ∧
      ∀ key, entries key ≠ none → key ∈ order := by
  cases run with
  | @create allocated empty assigned after allocateSelf dictionary assign items =>
    have emptyTyped := (allocateOwned_new_role dictionary).2
    have assignedTyped := (ufAttributeAssign_dictionaryFrame emptyTyped assign).trans emptyTyped
    have field : readAttribute assigned.heap (.reference self) "djs_forest" = some (.reference forest) := by
      rw [ufAttributeAssign_read assign "djs_forest"]
      rfl
    exact init_complete items field assignedTyped (by intro key present; exact False.elim (present rfl))

theorem sourceUfSweep_traversalForestOrderComplete {before after : OwnedHeap}
    {tree children intervals reverse graph pred parents types self forest : Nat} {accepted : Bool}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (registry : GraphCellRegistry before pred)
    (run : SourceUfSweepTraversalRun pred tree intervals reverse parents types self forest before after accepted) :
    ∃ entries order, after.heap forest = some (.dictionary entries order) ∧
      ∀ key, entries key ≠ none → key ∈ order := by
  cases run with
  | @traverse prefixed after indices accepted prefixRun keys outer =>
    have distinct := sourceUfSweep_seedForestTableDistinct storage registry prefixRun
    have constructed : ∃ entries order, prefixed.heap forest = some (.dictionary entries order) ∧
        ∀ key, entries key ≠ none → key ∈ order := by
      cases prefixRun with
      | execute seed call =>
        cases call with
        | call keysRead constructor => exact sourceOfflineDsuConstructor_forestOrderComplete constructor
    obtain ⟨entries,order,typed,complete⟩ := constructed
    have frame := sourceUfSweep_outerPayloadFrame outer
    exact ⟨entries,order,(frame.dictionaries forest entries order typed distinct.1 distinct.2).trans typed,complete⟩

theorem sourceUfSweep_returnForestOrderComplete {before after : OwnedHeap}
    {tree children intervals reverse graph pred parents types self forest tuple : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (registry : GraphCellRegistry before pred)
    (run : SourceUfSweepReturnRun pred tree intervals reverse parents types self forest tuple before after) :
    ∃ entries order, after.heap forest = some (.dictionary entries order) ∧
      ∀ key, entries key ≠ none → key ∈ order := by
  cases run with
  | returned traversal allocate =>
    obtain ⟨entries,order,typed,complete⟩ := sourceUfSweep_traversalForestOrderComplete storage registry traversal
    exact ⟨entries,order,(allocateOwned_existingObjects allocate _ _ typed).trans typed,complete⟩

end LNF.Reducible.DfsD3
''')
