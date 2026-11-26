module

public import LNF.Reducible.SourceRedSeqStateConstructor

public section

/-! Exact maintained LNF writes/delete effects. Counts/header/type contents
    may change. Current storage and every OTHER owned object follow actual
    receivers and constructor-derived roles; no after interface or frame. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SourceLnfOutsideRegion (role : StorageRole) : Prop :=
  role ≠ .privateStorage 30 ∧ role ≠ .privateStorage 31 ∧ role ≠ .privateStorage 32

@[expose] def SourceLnfOutsideFrame (before after : OwnedHeap) : Prop := StoredRegionFrame before after SourceLnfOutsideRegion

theorem sourceLnfOutsideFrame_trans {before middle after : OwnedHeap}
    (first : SourceLnfOutsideFrame before middle) (second : SourceLnfOutsideFrame middle after) : SourceLnfOutsideFrame before after :=
  storedRegionFrame_trans first second

theorem sourceLnfDictionaryMutation_arrayFrame {before after : Heap} {address : Nat} {values : List Value}
    (typed : before address = some (.array values)) (run : DictionaryMutation before after) : after address = before address := by
  cases run with
  | @change target entries next order nextOrder dictionary =>
    exact replaceObject_other _ _ _ _ (by intro same; rw [same,dictionary] at typed; cases typed)

theorem sourceLnfDictionaryView_delete {before after : Heap} {receiver : Value} {key : Int} {address : Nat}
    (view : ∃ entries order, before address = some (.dictionary entries order))
    (run : dictionaryDelete before receiver key = some after) : ∃ entries order, after address = some (.dictionary entries order) := by
  obtain ⟨entries,order,typed⟩ := view
  cases mutation : dictionaryDelete_mutation run with
  | @change target old next oldOrder nextOrder targetRead =>
    by_cases same : address = target
    · subst address; exact ⟨next,nextOrder,replaceObject_at _ _ _⟩
    · exact ⟨entries,order,(replaceObject_other _ _ _ _ same).trans typed⟩

theorem sourceLnfStateMemory_dictionaryDelete {before : OwnedHeap} {after : Heap} {layout : SourceLnfStateLayout}
    {receiver : Value} {key : Int} (memory : SourceLnfStateMemory before layout)
    (run : dictionaryDelete before.heap receiver key = some after) : SourceLnfStateMemory ⟨after,before.owners⟩ layout := by
  obtain ⟨values,counts⟩ := memory.countsTyped
  have mutation := dictionaryDelete_mutation run
  exact ⟨memory.countsOwned,memory.headersOwned,memory.typesOwned,memory.entriesOwned,memory.tupleOwned,
    ⟨values,(sourceLnfDictionaryMutation_arrayFrame counts mutation).trans counts⟩,
    sourceLnfDictionaryView_delete memory.headersTyped run,sourceLnfDictionaryView_delete memory.typesTyped run,
    sourceLnfDictionaryView_delete memory.entriesTyped run,
    (sourceLnfDictionaryMutation_arrayFrame memory.tupleTyped mutation).trans memory.tupleTyped⟩

theorem sourceLnfStateMemory_countSet {before : OwnedHeap} {after : Heap} {layout : SourceLnfStateLayout} {index : Nat} {value : Value}
    (memory : SourceLnfStateMemory before layout)
    (run : arraySet before.heap (.reference layout.counts) index value = some after) : SourceLnfStateMemory ⟨after,before.owners⟩ layout := by
  obtain ⟨values,counts⟩ := memory.countsTyped
  have result := arraySet_result counts run
  have frame := arraySet_roleFrame counts memory.countsOwned run
  have mutation := arraySet_mutation run
  refine ⟨memory.countsOwned,memory.headersOwned,memory.typesOwned,memory.entriesOwned,memory.tupleOwned,
    ⟨values.set index value,?_⟩,?_,?_,?_,(frame _ _ memory.tupleOwned (by decide)).trans memory.tupleTyped⟩
  · rw [result]; exact replaceObject_at _ _ _
  · obtain ⟨entries,order,typed⟩ := memory.headersTyped
    exact ⟨entries,order,(arrayMutation_dictionary _ _ mutation _ _ _ typed).trans typed⟩
  · obtain ⟨entries,order,typed⟩ := memory.typesTyped
    exact ⟨entries,order,(arrayMutation_dictionary _ _ mutation _ _ _ typed).trans typed⟩
  · obtain ⟨entries,order,typed⟩ := memory.entriesTyped
    exact ⟨entries,order,(arrayMutation_dictionary _ _ mutation _ _ _ typed).trans typed⟩

theorem sourceLnfMaintainedDictionary_storage {before : OwnedHeap} {after : Heap} {tree children intervals reverse succ pred address token : Nat}
    {entries next : Int → Option Value} {order nextOrder : List Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (typed : before.heap address = some (.dictionary entries order)) (owned : before.owners address = some (.privateStorage token))
    (tokens : token = 31 ∨ token = 32) (result : after = replaceObject before.heap address (.dictionary next nextOrder)) :
    CallerGraphStorage ⟨after,before.owners⟩ tree children intervals reverse succ pred ∧ SourceLnfOutsideFrame before ⟨after,before.owners⟩ := by
  have frame : RoleHeapFrame before.owners before.heap after (.privateStorage token) := by
    rw [result]; exact replaceOwned_roleFrame _ owned
  have dictDifferent : graphDictionaryRole ≠ .privateStorage token := by rcases tokens with rfl | rfl <;> decide
  have setDifferent : graphSuccessorRole ≠ .privateStorage token := by rcases tokens with rfl | rfl <;> decide
  refine ⟨⟨backendCore_otherDictionary storage.core typed owned (by simp) (by intro key; simp) (by simp) result,
    graphRegistry_roleFrame storage.successors frame dictDifferent setDifferent,
    graphRegistry_roleFrame storage.predecessors frame dictDifferent setDifferent⟩,?_⟩
  exact storedRegionFrame_ofRole frame (by
    intro role member
    rcases tokens with rfl | rfl
    · exact member.2.1
    · exact member.2.2)

inductive SourceLnfMaintainedWriteRun (layout : SourceLnfStateLayout) (before : OwnedHeap) : OwnedHeap → Prop where
  | count {after : Heap} {index : Nat} {value : Int}
      (write : arraySet before.heap (.reference layout.counts) index (.integer value) = some after) :
      SourceLnfMaintainedWriteRun layout before ⟨after,before.owners⟩
  | header {after : Heap} {key : Int} {value : Value}
      (write : dictionaryWrite before.heap (.reference layout.headers) key value = some after) :
      SourceLnfMaintainedWriteRun layout before ⟨after,before.owners⟩
  | kind {after : Heap} {key value : Int}
      (write : dictionaryWrite before.heap (.reference layout.types) key (.integer value) = some after) :
      SourceLnfMaintainedWriteRun layout before ⟨after,before.owners⟩
  | deleteHeader {after : Heap} {key : Int}
      (erase : dictionaryDelete before.heap (.reference layout.headers) key = some after) :
      SourceLnfMaintainedWriteRun layout before ⟨after,before.owners⟩
  | deleteKind {after : Heap} {key : Int}
      (erase : dictionaryDelete before.heap (.reference layout.types) key = some after) :
      SourceLnfMaintainedWriteRun layout before ⟨after,before.owners⟩

theorem sourceLnfMaintainedWriteRun_result {before after : OwnedHeap} {layout : SourceLnfStateLayout} {tree children intervals reverse succ pred : Nat}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred) (memory : SourceLnfStateMemory before layout)
    (run : SourceLnfMaintainedWriteRun layout before after) :
    CallerGraphStorage after tree children intervals reverse succ pred ∧ SourceLnfStateMemory after layout ∧ SourceLnfOutsideFrame before after := by
  cases run with
  | count write =>
    obtain ⟨values,typed⟩ := memory.countsTyped
    have mutation := arraySet_mutation write
    exact ⟨⟨backendCore_array storage.core mutation,graphRegistry_array storage.successors mutation,graphRegistry_array storage.predecessors mutation⟩,
      sourceLnfStateMemory_countSet memory write,storedRegionFrame_ofRole (arraySet_roleFrame typed memory.countsOwned write) (fun _ member => member.1)⟩
  | header write =>
    obtain ⟨entries,order,typed⟩ := memory.headersTyped
    have result := sourceLnfMaintainedDictionary_storage storage typed memory.headersOwned (Or.inl rfl) (by simpa [dictionaryWrite,typed] using write.symm)
    exact ⟨result.1,sourceLnfStateMemory_dictionaryWrite memory write,result.2⟩
  | kind write =>
    obtain ⟨entries,order,typed⟩ := memory.typesTyped
    have result := sourceLnfMaintainedDictionary_storage storage typed memory.typesOwned (Or.inr rfl) (by simpa [dictionaryWrite,typed] using write.symm)
    exact ⟨result.1,sourceLnfStateMemory_dictionaryWrite memory write,result.2⟩
  | deleteHeader erase =>
    obtain ⟨entries,order,typed⟩ := memory.headersTyped
    have result := sourceLnfMaintainedDictionary_storage storage typed memory.headersOwned (Or.inl rfl) (dictionaryDelete_result typed erase)
    exact ⟨result.1,sourceLnfStateMemory_dictionaryDelete memory erase,result.2⟩
  | deleteKind erase =>
    obtain ⟨entries,order,typed⟩ := memory.typesTyped
    have result := sourceLnfMaintainedDictionary_storage storage typed memory.typesOwned (Or.inr rfl) (dictionaryDelete_result typed erase)
    exact ⟨result.1,sourceLnfStateMemory_dictionaryDelete memory erase,result.2⟩

inductive SourceLnfMaintainedWriteHistory (layout : SourceLnfStateLayout) : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceLnfMaintainedWriteHistory layout state state
  | step {before middle after : OwnedHeap} (head : SourceLnfMaintainedWriteRun layout before middle)
      (tail : SourceLnfMaintainedWriteHistory layout middle after) : SourceLnfMaintainedWriteHistory layout before after

theorem sourceLnfMaintainedWriteHistory_trans {before middle after : OwnedHeap} {layout : SourceLnfStateLayout}
    (first : SourceLnfMaintainedWriteHistory layout before middle) (second : SourceLnfMaintainedWriteHistory layout middle after) : SourceLnfMaintainedWriteHistory layout before after := by
  induction first with
  | done => exact second
  | step head tail ih => exact .step head (ih second)

theorem sourceLnfMaintainedWriteHistory_result {before after : OwnedHeap} {layout : SourceLnfStateLayout} {tree children intervals reverse succ pred : Nat}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred) (memory : SourceLnfStateMemory before layout)
    (run : SourceLnfMaintainedWriteHistory layout before after) :
    CallerGraphStorage after tree children intervals reverse succ pred ∧ SourceLnfStateMemory after layout ∧ SourceLnfOutsideFrame before after := by
  induction run with
  | done => exact ⟨storage,memory,fun _ _ _ _ => ⟨rfl,rfl⟩⟩
  | step head tail ih =>
    have first := sourceLnfMaintainedWriteRun_result storage memory head
    have second := ih first.1 first.2.1
    exact ⟨second.1,second.2.1,sourceLnfOutsideFrame_trans first.2.2 second.2.2⟩

end LNF.Reducible.DfsD3
