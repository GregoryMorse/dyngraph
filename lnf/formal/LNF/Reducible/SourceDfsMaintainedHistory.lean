module

public import LNF.Reducible.SourceDfsMaintainedStorage

public section

/-! Finite actual primitive interleavings, independent of a fixed node domain.
    Every after heap is produced by a normal operation; dictionaries outside
    the child/interval/graph targets use actual write/delete, not a replacement
    certificate. Full source-method/control embedding remains separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive MaintainedBackendHistory (tree children intervals reverse graph : Nat) : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : MaintainedBackendHistory tree children intervals reverse graph state state
  | allocate {before middle after : OwnedHeap} {address : Nat} {role : StorageRole} {object : Object}
      (head : allocateOwned before address role object = some middle)
      (tail : MaintainedBackendHistory tree children intervals reverse graph middle after) :
      MaintainedBackendHistory tree children intervals reverse graph before after
  | childStore {before middle after : OwnedHeap} {key : Int} {address : Nat} {values : List Value}
      (head : OwnedArrayStoreRun before (.reference children) key address (.childList key) values middle)
      (tail : MaintainedBackendHistory tree children intervals reverse graph middle after) :
      MaintainedBackendHistory tree children intervals reverse graph before after
  | intervalStore {before middle after : OwnedHeap} {key : Int} {address : Nat} {values : List Value}
      (head : OwnedArrayStoreRun before (.reference intervals) key address (.intervalList key) values middle)
      (tail : MaintainedBackendHistory tree children intervals reverse graph middle after) :
      MaintainedBackendHistory tree children intervals reverse graph before after
  | array {before after : OwnedHeap} {middle : Heap} (head : ArrayMutation before.heap middle)
      (tail : MaintainedBackendHistory tree children intervals reverse graph ⟨middle, before.owners⟩ after) :
      MaintainedBackendHistory tree children intervals reverse graph before after
  | set {before after : OwnedHeap} {middle : Heap} (head : SetMutation before.heap middle)
      (tail : MaintainedBackendHistory tree children intervals reverse graph ⟨middle, before.owners⟩ after) :
      MaintainedBackendHistory tree children intervals reverse graph before after
  | graphStore {before middle after : OwnedHeap} {key : Int} {cell : Nat} {values : List Value}
      (head : SourceGraphCellStoreRun graph key cell values before middle)
      (tail : MaintainedBackendHistory tree children intervals reverse graph middle after) :
      MaintainedBackendHistory tree children intervals reverse graph before after
  | graphDelete {before after : OwnedHeap} {middle : Heap} {key : Int}
      (head : dictionaryDelete before.heap (.reference graph) key = some middle)
      (tail : MaintainedBackendHistory tree children intervals reverse graph ⟨middle, before.owners⟩ after) :
      MaintainedBackendHistory tree children intervals reverse graph before after
  | childDelete {before after : OwnedHeap} {middle : Heap} {key : Int}
      (head : dictionaryDelete before.heap (.reference children) key = some middle)
      (tail : MaintainedBackendHistory tree children intervals reverse graph ⟨middle, before.owners⟩ after) :
      MaintainedBackendHistory tree children intervals reverse graph before after
  | intervalDelete {before after : OwnedHeap} {middle : Heap} {key : Int}
      (head : dictionaryDelete before.heap (.reference intervals) key = some middle)
      (tail : MaintainedBackendHistory tree children intervals reverse graph ⟨middle, before.owners⟩ after) :
      MaintainedBackendHistory tree children intervals reverse graph before after
  | otherWrite {before after : OwnedHeap} {middle : Heap} {address : Nat} {role : StorageRole}
      {entries : Int → Option Value} {order : List Int} {key : Int} {value : Value}
      (typed : before.heap address = some (.dictionary entries order))
      (owned : before.owners address = some role) (allowed : MaintainedAuxiliaryRole role)
      (head : dictionaryWrite before.heap (.reference address) key value = some middle)
      (tail : MaintainedBackendHistory tree children intervals reverse graph ⟨middle, before.owners⟩ after) :
      MaintainedBackendHistory tree children intervals reverse graph before after
  | otherDelete {before after : OwnedHeap} {middle : Heap} {address : Nat} {role : StorageRole}
      {entries : Int → Option Value} {order : List Int} {key : Int}
      (typed : before.heap address = some (.dictionary entries order))
      (owned : before.owners address = some role) (allowed : MaintainedAuxiliaryRole role)
      (head : dictionaryDelete before.heap (.reference address) key = some middle)
      (tail : MaintainedBackendHistory tree children intervals reverse graph ⟨middle, before.owners⟩ after) :
      MaintainedBackendHistory tree children intervals reverse graph before after

theorem maintainedHistory_projection {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : MaintainedBackendHistory tree children intervals reverse graph before after) :
    MaintainedBackendStorage after tree children intervals reverse graph := by
  induction run with
  | done => exact storage
  | allocate head tail ih => exact ih (maintainedStorage_allocate storage head)
  | childStore head tail ih => exact ih (maintainedStorage_childStore storage head)
  | intervalStore head tail ih => exact ih (maintainedStorage_intervalStore storage head)
  | array head tail ih => exact ih (maintainedStorage_array storage head)
  | set head tail ih => exact ih (maintainedStorage_set storage head)
  | graphStore head tail ih => exact ih (maintainedStorage_graphStore storage head)
  | graphDelete head tail ih => exact ih (maintainedStorage_graphDelete storage head)
  | childDelete head tail ih => exact ih (maintainedStorage_childDelete storage head)
  | intervalDelete head tail ih => exact ih (maintainedStorage_intervalDelete storage head)
  | otherWrite typed owned allowed head tail ih => exact ih (maintainedStorage_otherWrite storage typed owned allowed head)
  | otherDelete typed owned allowed head tail ih => exact ih (maintainedStorage_otherDelete storage typed owned allowed head)

theorem setMutation_attributeFrame {heap after : Heap} {tree : Nat} {entries : String → Option Value} {order : List String}
    (typed : heap tree = some (.attributes entries order)) (run : SetMutation heap after) : after tree = heap tree := by
  cases run with
  | change actual => exact replaceObject_other _ _ _ _ (by intro same; rw [same, actual] at typed; cases typed)

theorem graphCellStore_attributeFrame {before after : OwnedHeap} {tree graph cell : Nat} {key : Int} {values : List Value}
    {entries : String → Option Value} {order : List String}
    (typed : before.heap tree = some (.attributes entries order)) (run : SourceGraphCellStoreRun graph key cell values before after) :
    after.heap tree = before.heap tree := by
  cases run with
  | store allocate assign =>
    have frame := allocateOwned_existingObjects allocate _ _ typed
    exact (dictionaryMutation_attributeObjectFrame (frame.trans typed) (dictionaryWrite_dictionaryMutation assign)).trans frame

theorem maintainedHistory_attributeFrame {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    {entries : String → Option Value} {order : List String}
    (typed : before.heap tree = some (.attributes entries order))
    (run : MaintainedBackendHistory tree children intervals reverse graph before after) : after.heap tree = before.heap tree := by
  induction run with
  | done => rfl
  | allocate head tail ih =>
    have frame := allocateOwned_existingObjects head _ _ typed
    exact (ih (frame.trans typed)).trans frame
  | childStore head tail ih =>
    have frame := ownedArrayStore_attributeObjectFrame typed head
    exact (ih (frame.trans typed)).trans frame
  | intervalStore head tail ih =>
    have frame := ownedArrayStore_attributeObjectFrame typed head
    exact (ih (frame.trans typed)).trans frame
  | array head tail ih =>
    have frame := arrayMutation_attributes _ _ head _ _ _ typed
    exact (ih (frame.trans typed)).trans frame
  | set head tail ih =>
    have frame := setMutation_attributeFrame typed head
    exact (ih (frame.trans typed)).trans frame
  | graphStore head tail ih =>
    have frame := graphCellStore_attributeFrame typed head
    exact (ih (frame.trans typed)).trans frame
  | graphDelete head tail ih =>
    have frame := dictionaryMutation_attributeObjectFrame typed (dictionaryDelete_mutation head)
    exact (ih (frame.trans typed)).trans frame
  | childDelete head tail ih =>
    have frame := dictionaryMutation_attributeObjectFrame typed (dictionaryDelete_mutation head)
    exact (ih (frame.trans typed)).trans frame
  | intervalDelete head tail ih =>
    have frame := dictionaryMutation_attributeObjectFrame typed (dictionaryDelete_mutation head)
    exact (ih (frame.trans typed)).trans frame
  | otherWrite dictionary owned allowed head tail ih =>
    have frame := dictionaryMutation_attributeObjectFrame typed (dictionaryWrite_dictionaryMutation head)
    exact (ih (frame.trans typed)).trans frame
  | otherDelete dictionary owned allowed head tail ih =>
    have frame := dictionaryMutation_attributeObjectFrame typed (dictionaryDelete_mutation head)
    exact (ih (frame.trans typed)).trans frame

theorem dictionaryType_setMutation {heap after : Heap} {dictionary : Nat}
    (typed : ∃ entries order, heap dictionary = some (.dictionary entries order)) (run : SetMutation heap after) :
    ∃ entries order, after dictionary = some (.dictionary entries order) := by
  obtain ⟨entries, order, actual⟩ := typed
  exact ⟨entries, order, (setMutation_dictionary run actual).trans actual⟩

theorem graphCellStore_dictionaryType {before after : OwnedHeap} {dictionary graph cell : Nat} {key : Int} {values : List Value}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceGraphCellStoreRun graph key cell values before after) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | store allocate assign => exact dictionaryType_dictionaryMutation (dictionaryType_allocate typed allocate) (dictionaryWrite_dictionaryMutation assign)

theorem maintainedHistory_dictionaryType {before after : OwnedHeap} {tree children intervals reverse graph dictionary : Nat}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : MaintainedBackendHistory tree children intervals reverse graph before after) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  induction run with
  | done => exact typed
  | allocate head tail ih => exact ih (dictionaryType_allocate typed head)
  | childStore head tail ih => exact ih (dictionaryType_ownedArrayStore typed head)
  | intervalStore head tail ih => exact ih (dictionaryType_ownedArrayStore typed head)
  | array head tail ih => exact ih (dictionaryType_arrayMutation typed head)
  | set head tail ih => exact ih (dictionaryType_setMutation typed head)
  | graphStore head tail ih => exact ih (graphCellStore_dictionaryType typed head)
  | graphDelete head tail ih => exact ih (dictionaryType_dictionaryMutation typed (dictionaryDelete_mutation head))
  | childDelete head tail ih => exact ih (dictionaryType_dictionaryMutation typed (dictionaryDelete_mutation head))
  | intervalDelete head tail ih => exact ih (dictionaryType_dictionaryMutation typed (dictionaryDelete_mutation head))
  | otherWrite dictionary owned allowed head tail ih => exact ih (dictionaryType_dictionaryMutation typed (dictionaryWrite_dictionaryMutation head))
  | otherDelete dictionary owned allowed head tail ih => exact ih (dictionaryType_dictionaryMutation typed (dictionaryDelete_mutation head))

end LNF.Reducible.DfsD3
