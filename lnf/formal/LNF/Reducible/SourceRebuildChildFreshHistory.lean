module

public import LNF.Reducible.SourceRebuildChildCellFreshness

public section

/-! Actual maintained history transports reachable child-cell freshness and
    input occupancy together, including child deletion and foreign writes. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceHeapOccupancyExtension_dictionary {baseline heap after : Heap}
    (extension : SourceHeapOccupancyExtension baseline heap) (run : DictionaryMutation heap after) :
    SourceHeapOccupancyExtension baseline after := by
  cases run with
  | change typed => exact sourceHeapOccupancyExtension_replace extension

theorem sourceHeapOccupancyExtension_array {baseline heap after : Heap}
    (extension : SourceHeapOccupancyExtension baseline heap) (run : ArrayMutation heap after) :
    SourceHeapOccupancyExtension baseline after := by
  cases run with
  | change typed => exact sourceHeapOccupancyExtension_replace extension

theorem sourceHeapOccupancyExtension_set {baseline heap after : Heap}
    (extension : SourceHeapOccupancyExtension baseline heap) (run : SetMutation heap after) :
    SourceHeapOccupancyExtension baseline after := by
  cases run with
  | change typed => exact sourceHeapOccupancyExtension_replace extension

private theorem freshFrame {baseline heap after : Heap} {children : Nat}
    (domain : SourceRebuildChildCellFreshDomain baseline heap children)
    (frame : after children = heap children) :
    SourceRebuildChildCellFreshDomain baseline after children := by
  intro node cell read
  exact domain node cell (by simpa only [readSubscript,frame] using read)

private theorem allocatedFreshDomain {baseline : Heap} {before after : OwnedHeap}
    {children address : Nat} {role : StorageRole} {object : Object}
    (typed : ∃ entries order, before.heap children = some (.dictionary entries order))
    (domain : SourceRebuildChildCellFreshDomain baseline before.heap children)
    (run : allocateOwned before address role object = some after) :
    SourceRebuildChildCellFreshDomain baseline after.heap children := by
  obtain ⟨entries,order,typed⟩ := typed
  exact freshFrame domain (allocateOwned_existingObjects run _ _ typed)

private theorem storedFreshDomain {baseline : Heap} {before after : OwnedHeap}
    {children address : Nat} {key : Int} {values : List Value}
    (typed : ∃ entries order, before.heap children = some (.dictionary entries order))
    (extension : SourceHeapOccupancyExtension baseline before.heap)
    (domain : SourceRebuildChildCellFreshDomain baseline before.heap children)
    (run : OwnedArrayStoreRun before (.reference children) key address (.childList key) values after) :
    SourceRebuildChildCellFreshDomain baseline after.heap children := by
  cases run with
  | store allocate assign =>
    obtain ⟨entries,order,typed⟩ := typed
    have current := (allocateOwned_existingObjects allocate _ _ typed).trans typed
    have result := dictionaryWrite_dictionary _ _ children entries order key (.reference address) current assign
    intro node cell read
    by_cases same : node = key
    · have equal : address = cell := by simpa [readSubscript,result,same] using read
      rw [← equal]
      exact sourceHeapOccupancyExtension_fresh extension allocate
    · exact domain node cell (by simpa [readSubscript,result,typed,same] using read)

private theorem deletedFreshDomain {baseline heap after : Heap} {children : Nat} {key : Int}
    (typed : ∃ entries order, heap children = some (.dictionary entries order))
    (domain : SourceRebuildChildCellFreshDomain baseline heap children)
    (run : dictionaryDelete heap (.reference children) key = some after) :
    SourceRebuildChildCellFreshDomain baseline after children := by
  obtain ⟨entries,order,typed⟩ := typed
  have result := dictionaryDelete_result typed run
  intro node cell read
  by_cases same : node = key
  · simp [readSubscript,result,replaceObject,same] at read
  · exact domain node cell (by simpa [readSubscript,result,replaceObject,typed,same] using read)

private theorem foreignWriteFresh {baseline : Heap} {before : OwnedHeap} {after : Heap}
    {children address : Nat} {role : StorageRole} {key : Int} {value : Value}
    (childOwned : before.owners children = some .childDictionary)
    (owned : before.owners address = some role) (different : role ≠ .childDictionary)
    (domain : SourceRebuildChildCellFreshDomain baseline before.heap children)
    (run : dictionaryWrite before.heap (.reference address) key value = some after) :
    SourceRebuildChildCellFreshDomain baseline after children := by
  have separate := storage_roles_separate before.owners children address .childDictionary role childOwned owned (Ne.symm different)
  exact freshFrame domain (dictionaryWrite_addressFrame run separate)

private theorem foreignDeleteFresh {baseline : Heap} {before : OwnedHeap} {after : Heap}
    {children address : Nat} {role : StorageRole} {key : Int}
    (childOwned : before.owners children = some .childDictionary)
    (owned : before.owners address = some role) (different : role ≠ .childDictionary)
    (domain : SourceRebuildChildCellFreshDomain baseline before.heap children)
    (run : dictionaryDelete before.heap (.reference address) key = some after) :
    SourceRebuildChildCellFreshDomain baseline after children := by
  have separate := storage_roles_separate before.owners children address .childDictionary role childOwned owned (Ne.symm different)
  exact freshFrame domain (dictionaryDelete_addressFrame run separate)

private theorem storedOccupancy {baseline : Heap} {before after : OwnedHeap}
    {receiver : Value} {address : Nat} {nativeKey : Int} {role : StorageRole} {values : List Value}
    (extension : SourceHeapOccupancyExtension baseline before.heap)
    (run : OwnedArrayStoreRun before receiver nativeKey address role values after) :
    SourceHeapOccupancyExtension baseline after.heap := by
  cases run with
  | store allocate assign =>
    exact sourceHeapOccupancyExtension_dictionary (sourceHeapOccupancyExtension_allocate extension allocate)
      (dictionaryWrite_dictionaryMutation assign)

theorem maintainedHistory_childCellFreshDomain {baseline : Heap} {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (extension : SourceHeapOccupancyExtension baseline before.heap)
    (domain : SourceRebuildChildCellFreshDomain baseline before.heap children)
    (run : MaintainedBackendHistory tree children intervals reverse graph before after) :
    SourceHeapOccupancyExtension baseline after.heap ∧ SourceRebuildChildCellFreshDomain baseline after.heap children := by
  induction run with
  | done => exact ⟨extension,domain⟩
  | @allocate before middle after address role object head tail ih =>
    obtain ⟨address,entries,order,reference,typed,owned⟩ := storage.core.children.dictionary
    have currentTyped : ∃ entries order, before.heap children = some (.dictionary entries order) := by
      simpa only [Value.reference.inj reference] using ⟨entries,order,typed⟩
    exact ih (maintainedStorage_allocate storage head) (sourceHeapOccupancyExtension_allocate extension head)
      (allocatedFreshDomain currentTyped domain head)
  | @childStore before middle after key address values head tail ih =>
    obtain ⟨address,entries,order,reference,typed,owned⟩ := storage.core.children.dictionary
    have currentTyped : ∃ entries order, before.heap children = some (.dictionary entries order) := by
      have same := Value.reference.inj reference
      simpa only [same] using ⟨entries,order,typed⟩
    exact ih (maintainedStorage_childStore storage head) (storedOccupancy extension head)
      (storedFreshDomain currentTyped extension domain head)
  | @intervalStore before middle after key address values head tail ih =>
    have conserved : SourceRebuildChildCellFreshDomain baseline middle.heap children := by
      cases head with
      | store allocate assign =>
        obtain ⟨address,entries,order,reference,typed,owned⟩ := storage.core.children.dictionary
        have same := Value.reference.inj reference
        subst address
        have allocated := allocatedFreshDomain ⟨entries,order,typed⟩ domain allocate
        have current := maintainedStorage_allocate storage allocate
        obtain ⟨clock⟩ := current.core.clock
        have owner := clock.intervalOwned
        rw [← Value.reference.inj clock.intervalReference] at owner
        exact foreignWriteFresh (childRegistry_dictionaryOwned current.core.children) owner (by decide) allocated assign
    exact ih (maintainedStorage_intervalStore storage head) (storedOccupancy extension head) conserved
  | array head tail ih =>
    obtain ⟨address,entries,order,reference,typed,owned⟩ := storage.core.children.dictionary
    have same := Value.reference.inj reference
    subst address
    exact ih (maintainedStorage_array storage head) (sourceHeapOccupancyExtension_array extension head)
      (freshFrame domain (arrayMutation_dictionary _ _ head _ _ _ typed))
  | @set before after middle head tail ih =>
    obtain ⟨address,entries,order,reference,typed,owned⟩ := storage.core.children.dictionary
    have same := Value.reference.inj reference
    subst address
    have frame : middle children = before.heap children := by
      cases head with
      | @change target values next actual =>
        exact replaceObject_other _ _ _ _ (by intro same; rw [same,actual] at typed; cases typed)
    exact ih (maintainedStorage_set storage head) (sourceHeapOccupancyExtension_set extension head) (freshFrame domain frame)
  | @graphStore before middle after key cell values head tail ih =>
    have nextExtension : SourceHeapOccupancyExtension baseline middle.heap := by
      cases head with
      | store allocate assign =>
        exact sourceHeapOccupancyExtension_dictionary (sourceHeapOccupancyExtension_allocate extension allocate)
          (dictionaryWrite_dictionaryMutation assign)
    have conserved : SourceRebuildChildCellFreshDomain baseline middle.heap children := by
      cases head with
      | store allocate assign =>
        obtain ⟨address,entries,order,reference,typed,owned⟩ := storage.core.children.dictionary
        have same := Value.reference.inj reference
        subst address
        have allocated := allocatedFreshDomain ⟨entries,order,typed⟩ domain allocate
        have current := maintainedStorage_allocate storage allocate
        exact foreignWriteFresh (childRegistry_dictionaryOwned current.core.children) current.graph.owned (by decide) allocated assign
    exact ih (maintainedStorage_graphStore storage head) nextExtension conserved
  | graphDelete head tail ih =>
    exact ih (maintainedStorage_graphDelete storage head)
      (sourceHeapOccupancyExtension_dictionary extension (dictionaryDelete_mutation head))
      (foreignDeleteFresh (childRegistry_dictionaryOwned storage.core.children) storage.graph.owned (by decide) domain head)
  | childDelete head tail ih =>
    obtain ⟨address,entries,order,reference,typed,owned⟩ := storage.core.children.dictionary
    have same := Value.reference.inj reference
    subst address
    exact ih (maintainedStorage_childDelete storage head)
      (sourceHeapOccupancyExtension_dictionary extension (dictionaryDelete_mutation head))
      (deletedFreshDomain ⟨entries,order,typed⟩ domain head)
  | intervalDelete head tail ih =>
    obtain ⟨clock⟩ := storage.core.clock
    have owner := clock.intervalOwned
    rw [← Value.reference.inj clock.intervalReference] at owner
    exact ih (maintainedStorage_intervalDelete storage head)
      (sourceHeapOccupancyExtension_dictionary extension (dictionaryDelete_mutation head))
      (foreignDeleteFresh (childRegistry_dictionaryOwned storage.core.children) owner (by decide) domain head)
  | @otherWrite before after middle address role entries order key value typed owned allowed head tail ih =>
    have different : role ≠ StorageRole.childDictionary := by cases allowed <;> simp
    exact ih (maintainedStorage_otherWrite storage typed owned allowed head)
      (sourceHeapOccupancyExtension_dictionary extension (dictionaryWrite_dictionaryMutation head))
      (foreignWriteFresh (childRegistry_dictionaryOwned storage.core.children) owned different domain head)
  | @otherDelete before after middle address role entries order key typed owned allowed head tail ih =>
    have different : role ≠ StorageRole.childDictionary := by cases allowed <;> simp
    exact ih (maintainedStorage_otherDelete storage typed owned allowed head)
      (sourceHeapOccupancyExtension_dictionary extension (dictionaryDelete_mutation head))
      (foreignDeleteFresh (childRegistry_dictionaryOwned storage.core.children) owned different domain head)

end LNF.Reducible.DfsD3
