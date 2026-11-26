module

public import LNF.Reducible.SourceFreshGraphNodeRecovery

public section

/-! Contents of actual list-valued dictionaries through node operations.
    Row separation follows BEFORE indexed ownership, not an after frame or
    fixed restored row address. The same primitive applies to child/clock rows. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem snapshotDictionaryLists_dataRead {heap : Heap} {dictionary : Nat} {data : Int → Option (List Value)} {order : List Int} {key : Int} {values : List Value}
    (view : SnapshotDictionaryLists heap dictionary data order) (actual : data key = some values) :
    ∃ cell, readSubscript heap (.reference dictionary) (.integer key) = some (.reference cell) ∧ heap cell = some (.array values) := by
  have present : view.entries key ≠ none := by
    intro missing
    have impossible := (view.absent key).mp missing
    rw [actual] at impossible
    cases impossible
  cases read : view.entries key with
  | none => exact False.elim (present read)
  | some value =>
    obtain ⟨cell,oldValues,reference,typed,oldActual⟩ := view.cells key value read
    have same : oldValues = values := Option.some.inj (oldActual.symm.trans actual)
    subst oldValues
    have result := read.trans (congrArg some reference)
    exact ⟨cell,by simpa only [SnapshotDictionaryLists.entries,readSubscript,view.typed] using result,typed⟩

theorem snapshotDictionaryLists_replaceRow {before : OwnedHeap} {dictionary cell : Nat} {key : Int}
    {family : Int → StorageRole} {data : Int → Option (List Value)} {order : List Int} {values : List Value}
    (view : SnapshotDictionaryLists before.heap dictionary data order)
    (injective : ∀ one two, family one = family two → one = two)
    (ownedRows : ∀ current value, readSubscript before.heap (.reference dictionary) (.integer current) = some value →
      ∃ address, value = .reference address ∧ before.owners address = some (family current))
    (read : readSubscript before.heap (.reference dictionary) (.integer key) = some (.reference cell)) :
    SnapshotDictionaryLists (replaceObject before.heap cell (.array values)) dictionary (snapshotListDataSet data key values) order := by
  have entryRead : snapshotStoredEntries before.heap dictionary key = some (.reference cell) := by
    simpa only [readSubscript,view.typed] using read
  obtain ⟨actual,oldValues,reference,array,oldData⟩ := view.cells key (.reference cell) entryRead
  have same : cell = actual := Value.reference.inj reference
  subst actual
  have dictionaryDifferent : dictionary ≠ cell := by
    intro equal
    rw [← equal,view.typed] at array
    cases array
  have dictionaryFrame := replaceObject_other before.heap cell dictionary (.array values) dictionaryDifferent
  obtain ⟨ownedCell,ownedReference,owned⟩ := ownedRows key (.reference cell) read
  have equalCell : cell = ownedCell := Value.reference.inj ownedReference
  rw [← equalCell] at owned
  apply snapshotDictionaryLists_ofRaw (dictionaryFrame.trans view.typed)
  · intro current
    by_cases sameKey : current = key
    · subst current
      simp [entryRead,snapshotListDataSet]
    · simpa [snapshotListDataSet,sameKey] using view.absent current
  · intro current value actualRead
    by_cases sameKey : current = key
    · subst current
      have equalValue : value = .reference cell := Option.some.inj (actualRead.symm.trans entryRead)
      exact ⟨cell,values,equalValue,replaceObject_at _ _ _,by simp [snapshotListDataSet]⟩
    · obtain ⟨other,oldValues,otherReference,otherTyped,actualData⟩ := view.cells current value actualRead
      have rawRead : readSubscript before.heap (.reference dictionary) (.integer current) = some value := by
        simpa only [readSubscript,view.typed,SnapshotDictionaryLists.entries] using actualRead
      obtain ⟨ownedOther,ownedOtherReference,otherOwned⟩ := ownedRows current value rawRead
      have equalOther : other = ownedOther := Value.reference.inj (otherReference.symm.trans ownedOtherReference)
      rw [← equalOther] at otherOwned
      have different : other ≠ cell := by
        intro equal
        rw [equal,owned] at otherOwned
        have equalRole := Option.some.inj otherOwned
        exact sameKey (injective current key equalRole.symm)
      exact ⟨other,oldValues,otherReference,(replaceObject_other _ _ _ _ different).trans otherTyped,
        by simpa [snapshotListDataSet,sameKey] using actualData⟩

theorem snapshotChildLists_append {before : OwnedHeap} {after : Heap} {dictionary cell : Nat} {key : Int} {value : Value}
    {data : Int → Option (List Value)} {order : List Int} {values : List Value}
    (registry : ChildCellRegistry before (.reference dictionary))
    (view : SnapshotDictionaryLists before.heap dictionary data order) (actual : data key = some values)
    (read : readSubscript before.heap (.reference dictionary) (.integer key) = some (.reference cell))
    (append : arrayAppend before.heap (.reference cell) value = some after) :
    SnapshotDictionaryLists after dictionary (snapshotListDataSet data key (values ++ [value])) order := by
  obtain ⟨found,foundRead,typed⟩ := snapshotDictionaryLists_dataRead view actual
  have same : cell = found := Value.reference.inj (Option.some.inj (read.symm.trans foundRead))
  subst found
  simp only [arrayAppend,typed,Option.some.injEq] at append
  rw [← append]
  apply snapshotDictionaryLists_replaceRow view (family := StorageRole.childList)
    (fun _ _ sameRole => StorageRole.childList.inj sameRole) _ read
  intro current currentValue currentRead
  obtain ⟨address,entries,reference,owned,array⟩ := registry.cells current currentValue currentRead
  exact ⟨address,reference,owned⟩

theorem snapshotChildLists_remove {before : OwnedHeap} {after : Heap} {dictionary cell : Nat} {key : Int} {value : Value}
    {data : Int → Option (List Value)} {order : List Int} {values : List Value}
    (registry : ChildCellRegistry before (.reference dictionary))
    (view : SnapshotDictionaryLists before.heap dictionary data order) (actual : data key = some values)
    (read : readSubscript before.heap (.reference dictionary) (.integer key) = some (.reference cell))
    (erase : arrayRemove before.heap (.reference cell) value = some after) :
    SnapshotDictionaryLists after dictionary (snapshotListDataSet data key (values.erase value)) order := by
  obtain ⟨found,foundRead,typed⟩ := snapshotDictionaryLists_dataRead view actual
  have same : cell = found := Value.reference.inj (Option.some.inj (read.symm.trans foundRead))
  subst found
  simp only [arrayRemove,typed] at erase
  split at erase
  · have output := Option.some.inj erase
    rw [← output]
    apply snapshotDictionaryLists_replaceRow view (family := StorageRole.childList)
      (fun _ _ sameRole => StorageRole.childList.inj sameRole) _ read
    intro current currentValue currentRead
    obtain ⟨address,entries,reference,owned,array⟩ := registry.cells current currentValue currentRead
    exact ⟨address,reference,owned⟩
  · cases erase

theorem snapshotDictionaryLists_otherWrite {heap after : Heap} {dictionary target : Nat} {key : Int} {value : Value}
    {data : Int → Option (List Value)} {order : List Int}
    (view : SnapshotDictionaryLists heap dictionary data order) (different : dictionary ≠ target)
    (write : dictionaryWrite heap (.reference target) key value = some after) : SnapshotDictionaryLists after dictionary data order := by
  apply snapshotDictionaryLists_ofRaw ((dictionaryWrite_addressFrame write different).trans view.typed) view.absent
  intro current entry read
  obtain ⟨cell,values,reference,typed,actual⟩ := view.cells current entry read
  exact ⟨cell,values,reference,(dictionaryWrite_array_frame typed write).trans typed,actual⟩

theorem snapshotDictionaryLists_delete {heap after : Heap} {dictionary : Nat} {key : Int}
    {data : Int → Option (List Value)} {order : List Int}
    (view : SnapshotDictionaryLists heap dictionary data order)
    (erase : dictionaryDelete heap (.reference dictionary) key = some after) :
    SnapshotDictionaryLists after dictionary (fun current => if current = key then none else data current) (order.erase key) := by
  have output := dictionaryDelete_result view.typed erase
  apply snapshotDictionaryLists_ofRaw (by rw [output]; exact replaceObject_at _ _ _)
  · intro current
    by_cases same : current = key
    · simp [same]
    · simpa [same] using view.absent current
  · intro current value read
    by_cases same : current = key
    · simp [same] at read
    · have oldRead : view.entries current = some value := by simpa [same,SnapshotDictionaryLists.entries] using read
      obtain ⟨cell,values,reference,typed,actual⟩ := view.cells current value oldRead
      have different : cell ≠ dictionary := by intro equal; rw [equal,view.typed] at typed; cases typed
      exact ⟨cell,values,reference,by rw [output]; exact (replaceObject_other _ _ _ _ different).trans typed,
        by simpa [same] using actual⟩

end LNF.Reducible.DfsD3
