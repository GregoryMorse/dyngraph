module

public import LNF.Reducible.SourceRebuildScanPendingKeys

public section

/-! Finite necessary dependency of next-iteration root_succ reads: actual
    maintained native operations preserve array type, although values change. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem dictionaryMutation_arrayShape {heap after : Heap} {address : Nat} {values : List Value}
    (typed : heap address = some (.array values)) (run : DictionaryMutation heap after) :
    after address = some (.array values) := by
  cases run with
  | change actual =>
    exact (replaceObject_other _ _ _ _ (by intro same; rw [same,actual] at typed; cases typed)).trans typed

private theorem setMutation_arrayShape {heap after : Heap} {address : Nat} {values : List Value}
    (typed : heap address = some (.array values)) (run : SetMutation heap after) :
    after address = some (.array values) := by
  cases run with
  | change actual =>
    exact (replaceObject_other _ _ _ _ (by intro same; rw [same,actual] at typed; cases typed)).trans typed

private theorem arrayMutation_arrayShape {heap after : Heap} {address : Nat} {values : List Value}
    (typed : heap address = some (.array values)) (run : ArrayMutation heap after) :
    ∃ current : List Value, after address = some (.array current) := by
  cases run with
  | @change changed old next actual =>
    by_cases same : address = changed
    · exact ⟨next,by simp [same,replaceObject]⟩
    · exact ⟨values,(replaceObject_other _ _ _ _ same).trans typed⟩

private theorem ownedArrayStore_arrayShape {before after : OwnedHeap} {address cell : Nat}
    {dictionary : Value} {key : Int} {role : StorageRole} {values stored : List Value}
    (typed : before.heap address = some (.array values))
    (run : OwnedArrayStoreRun before dictionary key cell role stored after) :
    after.heap address = some (.array values) := by
  cases run with
  | store allocate assign =>
    have allocated := (allocateOwned_existingObjects allocate _ _ typed).trans typed
    exact (dictionaryWrite_array_frame allocated assign).trans allocated

theorem maintainedHistory_nativeArrayShape {before after : OwnedHeap}
    {tree children intervals reverse graph address : Nat} {values : List Value}
    (typed : before.heap address = some (.array values))
    (run : MaintainedBackendHistory tree children intervals reverse graph before after) :
    ∃ current : List Value, after.heap address = some (.array current) := by
  induction run generalizing values with
  | done => exact ⟨values,typed⟩
  | allocate head tail ih => exact ih ((allocateOwned_existingObjects head _ _ typed).trans typed)
  | childStore head tail ih => exact ih (ownedArrayStore_arrayShape typed head)
  | intervalStore head tail ih => exact ih (ownedArrayStore_arrayShape typed head)
  | array head tail ih =>
    obtain ⟨current,currentTyped⟩ := arrayMutation_arrayShape typed head
    exact ih currentTyped
  | set head tail ih => exact ih (setMutation_arrayShape typed head)
  | graphStore head tail ih =>
    cases head with
    | store allocate assign =>
      have allocated := (allocateOwned_existingObjects allocate _ _ typed).trans typed
      exact ih ((dictionaryWrite_array_frame allocated assign).trans allocated)
  | graphDelete head tail ih => exact ih (dictionaryMutation_arrayShape typed (dictionaryDelete_mutation head))
  | childDelete head tail ih => exact ih (dictionaryMutation_arrayShape typed (dictionaryDelete_mutation head))
  | intervalDelete head tail ih => exact ih (dictionaryMutation_arrayShape typed (dictionaryDelete_mutation head))
  | otherWrite dictionary owned allowed head tail ih => exact ih ((dictionaryWrite_array_frame typed head).trans typed)
  | otherDelete dictionary owned allowed head tail ih => exact ih (dictionaryMutation_arrayShape typed (dictionaryDelete_mutation head))

end LNF.Reducible.DfsD3
