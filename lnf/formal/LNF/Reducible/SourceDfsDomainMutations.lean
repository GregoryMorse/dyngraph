module

public import LNF.Reducible.SourceDfsGraphRegistry

public section

/-! Actual normal native dictionary deletion and set payload changes. These
    preserve storage provenance while permitting vertex removal and arbitrary
    graph payload changes; no unchanged graph or after registry is an input. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def dictionaryDelete (heap : Heap) (receiver : Value) (key : Int) : Option Heap :=
  match receiver with
  | .reference address =>
    match heap address with
    | some (.dictionary entries order) =>
      match entries key with
      | none => none
      | some _ => some (replaceObject heap address
          (.dictionary (fun current => if current = key then none else entries current) (order.erase key)))
    | _ => none
  | _ => none

theorem dictionaryDelete_result {heap after : Heap} {address : Nat} {key : Int}
    {entries : Int → Option Value} {order : List Int}
    (typed : heap address = some (.dictionary entries order))
    (run : dictionaryDelete heap (.reference address) key = some after) :
    after = replaceObject heap address
      (.dictionary (fun current => if current = key then none else entries current) (order.erase key)) := by
  cases found : entries key <;> simp [dictionaryDelete, typed, found] at run
  exact run.symm

theorem dictionaryDelete_mutation {heap after : Heap} {receiver : Value} {key : Int}
    (run : dictionaryDelete heap receiver key = some after) : DictionaryMutation heap after := by
  cases receiver <;> simp [dictionaryDelete] at run
  rename_i address
  cases typed : heap address <;> simp [typed] at run
  rename_i object
  cases object <;> simp at run
  rename_i entries order
  cases found : entries key <;> simp [found] at run
  rw [← run]
  exact .change typed

theorem dictionaryDelete_roleFrame {before : OwnedHeap} {after : Heap} {address : Nat} {key : Int}
    {entries : Int → Option Value} {order : List Int} {role : StorageRole}
    (typed : before.heap address = some (.dictionary entries order)) (owned : before.owners address = some role)
    (run : dictionaryDelete before.heap (.reference address) key = some after) :
    RoleHeapFrame before.owners before.heap after role := by
  rw [dictionaryDelete_result typed run]
  exact replaceOwned_roleFrame _ owned

theorem dictionaryDelete_lookup {heap after : Heap} {address : Nat} {key current : Int}
    {entries : Int → Option Value} {order : List Int}
    (typed : heap address = some (.dictionary entries order))
    (run : dictionaryDelete heap (.reference address) key = some after) :
    readSubscript after (.reference address) (.integer current) =
      if current = key then none else readSubscript heap (.reference address) (.integer current) := by
  simp [dictionaryDelete_result typed run, replaceObject, readSubscript, typed]

theorem childRegistry_afterDelete {before : OwnedHeap} {after : Heap} {receiver : Value} {key : Int}
    (registry : ChildCellRegistry before receiver)
    (run : dictionaryDelete before.heap receiver key = some after) :
    ChildCellRegistry ⟨after, before.owners⟩ receiver := by
  obtain ⟨address, entries, order, reference, typed, owned⟩ := registry.dictionary
  rw [reference] at run
  have result := dictionaryDelete_result typed run
  have target : after address = some (.dictionary
      (fun current => if current = key then none else entries current) (order.erase key)) := by
    simp [result, replaceObject]
  have frame := dictionaryDelete_roleFrame typed owned run
  refine ⟨⟨address, _, _, reference, target, owned⟩, ?_⟩
  intro current value read
  have lookup : (if current = key then none else entries current) = some value := by
    simpa only [reference, readSubscript, target] using read
  by_cases same : current = key
  · simp [same] at lookup
  · have oldRead : readSubscript before.heap receiver (.integer current) = some value := by
      simpa [reference, readSubscript, typed, same] using lookup
    obtain ⟨cell, values, equal, cellOwned, array⟩ := registry.cells current value oldRead
    exact ⟨cell, values, equal, cellOwned, (frame cell _ cellOwned (by simp)).trans array⟩

def timestampStorage_afterDelete {owners : StorageOwners} {heap after : Heap} {intervals reverse : Value} {key : Int}
    (storage : TimestampStorage owners heap intervals reverse)
    (run : dictionaryDelete heap intervals key = some after) : TimestampStorage owners after intervals reverse where
  intervalAddress := storage.intervalAddress
  intervalReference := storage.intervalReference
  intervalOwned := storage.intervalOwned
  intervalEntries := fun current => if current = key then none else storage.intervalEntries current
  intervalOrder := storage.intervalOrder.erase key
  intervalHeap := by
    rw [storage.intervalReference] at run
    simp [dictionaryDelete_result storage.intervalHeap run, replaceObject]
  reverseAddress := storage.reverseAddress
  reverseReference := storage.reverseReference
  reverseOwned := storage.reverseOwned
  cellsOwned := by
    intro current value read
    rw [storage.intervalReference] at run
    have lookup := dictionaryDelete_lookup (current := current) storage.intervalHeap run
    rw [← storage.intervalReference] at lookup
    rw [lookup] at read
    by_cases same : current = key
    · simp [same] at read
    · exact storage.cellsOwned current value (by simpa [same] using read)

theorem graphRegistry_delete {before : OwnedHeap} {after : Heap} {dictionary : Nat} {key : Int}
    (registry : GraphCellRegistry before dictionary)
    (run : dictionaryDelete before.heap (.reference dictionary) key = some after) :
    GraphCellRegistry ⟨after, before.owners⟩ dictionary := by
  obtain ⟨entries, order, typed⟩ := registry.typed
  have result := dictionaryDelete_result typed run
  have target : after dictionary = some (.dictionary
      (fun current => if current = key then none else entries current) (order.erase key)) := by
    simp [result, replaceObject]
  refine ⟨registry.owned, ⟨_, _, target⟩, ?_⟩
  intro current value read
  have lookup := dictionaryDelete_lookup (current := current) typed run
  rw [lookup] at read
  by_cases same : current = key
  · simp [same] at read
  · obtain ⟨cell, values, equal, owned, actual⟩ := registry.cells current value (by simpa [same] using read)
    have frame := dictionaryDelete_roleFrame typed registry.owned run
    exact ⟨cell, values, equal, owned, (frame cell _ owned (by simp [graphSuccessorRole, graphDictionaryRole])).trans actual⟩

theorem setMutation_dictionary {heap after : Heap} {address : Nat} {entries : Int → Option Value} {order : List Int}
    (run : SetMutation heap after) (typed : heap address = some (.dictionary entries order)) : after address = heap address := by
  cases run with
  | @change cell values next actual =>
    exact replaceObject_other _ _ _ _ (by intro same; rw [same, actual] at typed; cases typed)

theorem childRegistry_afterSet {before : OwnedHeap} {after : Heap} {receiver : Value}
    (registry : ChildCellRegistry before receiver) (run : SetMutation before.heap after) :
    ChildCellRegistry ⟨after, before.owners⟩ receiver := by
  obtain ⟨dictionary, entries, order, reference, typed, owned⟩ := registry.dictionary
  have frame := setMutation_dictionary run typed
  refine ⟨⟨dictionary, entries, order, reference, frame.trans typed, owned⟩, ?_⟩
  intro key value read
  have oldRead : readSubscript before.heap receiver (.integer key) = some value := by
    simpa only [reference, readSubscript, frame] using read
  obtain ⟨address, values, equal, cellOwned, array⟩ := registry.cells key value oldRead
  cases run with
  | @change cell old next actual =>
    exact ⟨address, values, equal, cellOwned,
      (replaceObject_other _ _ _ _ (by intro same; rw [same, actual] at array; cases array)).trans array⟩

def timestampStorage_afterSet {owners : StorageOwners} {heap after : Heap} {intervals reverse : Value}
    (storage : TimestampStorage owners heap intervals reverse) (run : SetMutation heap after) :
    TimestampStorage owners after intervals reverse where
  intervalAddress := storage.intervalAddress
  intervalReference := storage.intervalReference
  intervalOwned := storage.intervalOwned
  intervalEntries := storage.intervalEntries
  intervalOrder := storage.intervalOrder
  intervalHeap := (setMutation_dictionary run storage.intervalHeap).trans storage.intervalHeap
  reverseAddress := storage.reverseAddress
  reverseReference := storage.reverseReference
  reverseOwned := storage.reverseOwned
  cellsOwned := by
    intro key value read
    have oldRead : readSubscript heap intervals (.integer key) = some value := by
      simpa only [storage.intervalReference, readSubscript, setMutation_dictionary run storage.intervalHeap] using read
    exact storage.cellsOwned key value oldRead

theorem backendCore_set {before : OwnedHeap} {after : Heap} {tree children intervals reverse : Nat}
    (core : BackendStorageCore before tree children intervals reverse) (run : SetMutation before.heap after) :
    BackendStorageCore ⟨after, before.owners⟩ tree children intervals reverse := by
  obtain ⟨fields, live⟩ := treeFieldRegistry_set core.fields run
  obtain ⟨clock⟩ := core.clock
  exact ⟨live core.live, fields, childRegistry_afterSet core.children run, ⟨timestampStorage_afterSet clock run⟩⟩

theorem backendCore_childDelete {before : OwnedHeap} {after : Heap} {tree children intervals reverse : Nat} {key : Int}
    (core : BackendStorageCore before tree children intervals reverse)
    (run : dictionaryDelete before.heap (.reference children) key = some after) :
    BackendStorageCore ⟨after, before.owners⟩ tree children intervals reverse := by
  obtain ⟨address, entries, order, reference, typed, owned⟩ := core.children.dictionary
  have frame := dictionaryDelete_roleFrame typed owned (by simpa [reference] using run)
  obtain ⟨fields, live⟩ := treeFieldRegistry_dictionary core.fields (dictionaryDelete_mutation run)
  obtain ⟨clock⟩ := core.clock
  exact ⟨live core.live, fields, childRegistry_afterDelete core.children run,
    ⟨timestampStorage_afterRoleFrame clock frame (by simp)⟩⟩

theorem backendCore_intervalDelete {before : OwnedHeap} {after : Heap} {tree children intervals reverse : Nat} {key : Int}
    (core : BackendStorageCore before tree children intervals reverse)
    (run : dictionaryDelete before.heap (.reference intervals) key = some after) :
    BackendStorageCore ⟨after, before.owners⟩ tree children intervals reverse := by
  obtain ⟨clock⟩ := core.clock
  have frame := dictionaryDelete_roleFrame clock.intervalHeap clock.intervalOwned
    (by simpa [clock.intervalReference] using run)
  obtain ⟨fields, live⟩ := treeFieldRegistry_dictionary core.fields (dictionaryDelete_mutation run)
  exact ⟨live core.live, fields, childRegistry_afterRole core.children frame (by simp) (by intro key; simp),
    ⟨timestampStorage_afterDelete clock run⟩⟩

end LNF.Reducible.DfsD3
