module

public import LNF.Reducible.SourceDfsRebuildOuter

public section

/-! Actual private hybrid-frame string-key writes. Their owner is constructed
    by source frame allocation, distinct from the Tree attribute object despite
    both using Object.attributes payloads. No after-state certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem stringKeyWrite_beforeType {heap after : Heap} {address : Nat} {name : String} {value : Value}
    (run : stringKeyWrite heap (.reference address) name value = some after) :
    ∃ entries order, heap address = some (.attributes entries order) := by
  cases typed : heap address <;> simp [stringKeyWrite, typed] at run
  rename_i object
  cases object <;> try simp at run
  rename_i entries order
  exact ⟨entries, order, rfl⟩

theorem maintainedStorage_privateFrameWrite {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph address : Nat} {name : String} {value : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners address = some privateFrameRole)
    (run : stringKeyWrite before.heap (.reference address) name value = some after) :
    MaintainedBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graph := by
  obtain ⟨entries, order, typed⟩ := stringKeyWrite_beforeType run
  have frame := stringKeyWrite_roleFrame typed owned run
  have treeFrame := frame tree .treeAttributes storage.core.fields.owned (by simp [privateFrameRole])
  obtain ⟨clock⟩ := storage.core.clock
  have live : StorageLive ⟨after, before.owners⟩ := by
    rw [stringKeyWrite_result typed run]
    exact replaceObject_storageLive _ _ storage.core.live
  exact ⟨⟨live, treeFieldRegistry_heapFrame storage.core.fields treeFrame,
    childRegistry_afterRole storage.core.children frame (by simp [privateFrameRole]) (by intro key; simp [privateFrameRole]),
    ⟨timestampStorage_afterRoleFrame clock frame (by simp [privateFrameRole])⟩⟩,
    graphRegistry_roleFrame storage.graph frame (by simp [graphDictionaryRole, privateFrameRole])
      (by simp [graphSuccessorRole, privateFrameRole])⟩

theorem privateFrameWrite_treeAttributeFrame {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph address : Nat} {name : String} {value : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners address = some privateFrameRole)
    (run : stringKeyWrite before.heap (.reference address) name value = some after) :
    after tree = before.heap tree := by
  obtain ⟨entries, order, typed⟩ := stringKeyWrite_beforeType run
  exact stringKeyWrite_roleFrame typed owned run tree .treeAttributes storage.core.fields.owned (by simp [privateFrameRole])

theorem privateStringWrite_dictionaryType {heap after : Heap} {address dictionary : Nat} {name : String} {value : Value}
    (typedDictionary : ∃ entries order, heap dictionary = some (.dictionary entries order))
    (run : stringKeyWrite heap (.reference address) name value = some after) :
    ∃ entries order, after dictionary = some (.dictionary entries order) := by
  obtain ⟨entries, order, typed⟩ := stringKeyWrite_beforeType run
  obtain ⟨data, keyOrder, dictionaryRead⟩ := typedDictionary
  rw [stringKeyWrite_result typed run]
  exact ⟨data, keyOrder, (replaceObject_other _ _ _ _ (by intro same; rw [same, typed] at dictionaryRead; cases dictionaryRead)).trans dictionaryRead⟩

inductive SourceMaintainedHistory (tree children intervals reverse graph : Nat) : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceMaintainedHistory tree children intervals reverse graph state state
  | primitives {before middle after : OwnedHeap}
      (head : MaintainedBackendHistory tree children intervals reverse graph before middle)
      (tail : SourceMaintainedHistory tree children intervals reverse graph middle after) :
      SourceMaintainedHistory tree children intervals reverse graph before after
  | privateFrameWrite {before after : OwnedHeap} {middle : Heap} {address : Nat} {name : String} {value : Value}
      (owned : before.owners address = some privateFrameRole)
      (head : stringKeyWrite before.heap (.reference address) name value = some middle)
      (tail : SourceMaintainedHistory tree children intervals reverse graph ⟨middle, before.owners⟩ after) :
      SourceMaintainedHistory tree children intervals reverse graph before after
  | restore {before middle after : OwnedHeap} {snapshot : DfsRestoreInputs} {childTemporary intervalTemporary : Nat}
      (head : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before middle)
      (tail : SourceMaintainedHistory tree children intervals reverse graph middle after) :
      SourceMaintainedHistory tree children intervals reverse graph before after

theorem sourceMaintainedHistory_trans {before middle after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (first : SourceMaintainedHistory tree children intervals reverse graph before middle)
    (second : SourceMaintainedHistory tree children intervals reverse graph middle after) :
    SourceMaintainedHistory tree children intervals reverse graph before after := by
  induction first with
  | done => exact second
  | primitives head tail ih => exact .primitives head (ih second)
  | privateFrameWrite owned head tail ih => exact .privateFrameWrite owned head (ih second)
  | restore head tail ih => exact .restore head (ih second)

theorem sourceMaintainedHistory_ofPrimitives {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (run : MaintainedBackendHistory tree children intervals reverse graph before after) :
    SourceMaintainedHistory tree children intervals reverse graph before after := .primitives run (.done _)

theorem sourceMaintainedHistory_ofTransactions {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (run : SourceBackendTransactionHistory tree children intervals reverse graph before after) :
    SourceMaintainedHistory tree children intervals reverse graph before after := by
  induction run with
  | done => exact .done _
  | mutate head tail ih => exact .primitives head ih
  | restore head tail ih => exact .restore head ih

theorem sourceMaintainedHistory_projection {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceMaintainedHistory tree children intervals reverse graph before after) :
    MaintainedBackendStorage after tree children intervals reverse graph := by
  induction run with
  | done => exact storage
  | primitives head tail ih => exact ih (maintainedHistory_projection storage head)
  | privateFrameWrite owned head tail ih => exact ih (maintainedStorage_privateFrameWrite storage owned head)
  | restore head tail ih => exact ih (sourceDfsRestore_maintained storage head)

theorem sourceMaintainedHistory_attributeFrame {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    {entries : String → Option Value} {order : List String}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap tree = some (.attributes entries order))
    (run : SourceMaintainedHistory tree children intervals reverse graph before after) :
    after.heap tree = before.heap tree := by
  induction run with
  | done => rfl
  | primitives head tail ih =>
    have frame := maintainedHistory_attributeFrame typed head
    exact (ih (maintainedHistory_projection storage head) (frame.trans typed)).trans frame
  | privateFrameWrite owned head tail ih =>
    have frame := privateFrameWrite_treeAttributeFrame storage owned head
    exact (ih (maintainedStorage_privateFrameWrite storage owned head) (frame.trans typed)).trans frame
  | restore head tail ih =>
    have frame := sourceDfsRestore_attributeFrame typed head
    exact (ih (sourceDfsRestore_maintained storage head) (frame.trans typed)).trans frame

theorem sourceMaintainedHistory_dictionaryType {before after : OwnedHeap} {tree children intervals reverse graph dictionary : Nat}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceMaintainedHistory tree children intervals reverse graph before after) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  induction run with
  | done => exact typed
  | primitives head tail ih => exact ih (maintainedHistory_dictionaryType typed head)
  | privateFrameWrite owned head tail ih => exact ih (privateStringWrite_dictionaryType typed head)
  | restore head tail ih => exact ih (sourceDfsRestore_dictionaryType typed head)

end LNF.Reducible.DfsD3
