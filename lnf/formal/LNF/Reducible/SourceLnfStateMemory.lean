module

public import LNF.Reducible.SourceRedSeqDeletionRejection

public section

/-! Caller LNF fields use existing protected private role labels 30..34.
    These are logical annotations of actual allocations, not physical tags
    or a supplied separation certificate. Distinct ownership yields nonalias;
    existing source receiver-role frames then protect this caller payload. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure SourceLnfStateLayout where
  counts : Nat
  headers : Nat
  types : Nat
  entries : Nat
  tuple : Nat

@[expose] def sourceLnfStateTuple (layout : SourceLnfStateLayout) : List Value :=
  [.reference layout.counts, .reference layout.headers, .reference layout.types, .reference layout.entries]

@[expose] def sourceLnfStateCells (layout : SourceLnfStateLayout) : List (Nat × Nat) :=
  [(layout.counts,30), (layout.headers,31), (layout.types,32), (layout.entries,33), (layout.tuple,34)]

structure SourceLnfStateMemory (state : OwnedHeap) (layout : SourceLnfStateLayout) : Prop where
  countsOwned : state.owners layout.counts = some (.privateStorage 30)
  headersOwned : state.owners layout.headers = some (.privateStorage 31)
  typesOwned : state.owners layout.types = some (.privateStorage 32)
  entriesOwned : state.owners layout.entries = some (.privateStorage 33)
  tupleOwned : state.owners layout.tuple = some (.privateStorage 34)
  countsTyped : ∃ values, state.heap layout.counts = some (.array values)
  headersTyped : ∃ entries order, state.heap layout.headers = some (.dictionary entries order)
  typesTyped : ∃ entries order, state.heap layout.types = some (.dictionary entries order)
  entriesTyped : ∃ entries order, state.heap layout.entries = some (.dictionary entries order)
  tupleTyped : state.heap layout.tuple = some (.array (sourceLnfStateTuple layout))

theorem sourceLnfStateMemory_cells {state : OwnedHeap} {layout : SourceLnfStateLayout}
    (memory : SourceLnfStateMemory state layout) :
    ∀ address token, (address,token) ∈ sourceLnfStateCells layout → state.owners address = some (.privateStorage token) := by
  intro address token member
  simp [sourceLnfStateCells] at member
  rcases member with equal | equal | equal | equal | equal
  · rcases equal with ⟨rfl,rfl⟩; exact memory.countsOwned
  · rcases equal with ⟨rfl,rfl⟩; exact memory.headersOwned
  · rcases equal with ⟨rfl,rfl⟩; exact memory.typesOwned
  · rcases equal with ⟨rfl,rfl⟩; exact memory.entriesOwned
  · rcases equal with ⟨rfl,rfl⟩; exact memory.tupleOwned

theorem sourceLnfStateMemory_nonalias {state : OwnedHeap} {layout : SourceLnfStateLayout}
    {first second firstToken secondToken : Nat} (memory : SourceLnfStateMemory state layout)
    (one : (first,firstToken) ∈ sourceLnfStateCells layout) (two : (second,secondToken) ∈ sourceLnfStateCells layout)
    (different : firstToken ≠ secondToken) : first ≠ second := by
  exact storage_roles_separate state.owners first second _ _ (sourceLnfStateMemory_cells memory _ _ one)
    (sourceLnfStateMemory_cells memory _ _ two) (by intro same; exact different (StorageRole.privateStorage.inj same))

theorem sourceLnfStateMemory_backendNonalias {state : OwnedHeap} {layout : SourceLnfStateLayout}
    {address token backend : Nat} {role : StorageRole} (memory : SourceLnfStateMemory state layout)
    (cell : (address,token) ∈ sourceLnfStateCells layout) (owned : state.owners backend = some role)
    (notPrivate : ∀ allocation, role ≠ .privateStorage allocation) : address ≠ backend :=
  storage_roles_separate state.owners address backend _ _ (sourceLnfStateMemory_cells memory _ _ cell) owned
    (Ne.symm (notPrivate token))

theorem sourceLnfStateMemory_tupleReads {state : OwnedHeap} {layout : SourceLnfStateLayout}
    (memory : SourceLnfStateMemory state layout) :
    readSubscript state.heap (.reference layout.tuple) (.integer 0) = some (.reference layout.counts) ∧
    readSubscript state.heap (.reference layout.tuple) (.integer 1) = some (.reference layout.headers) ∧
    readSubscript state.heap (.reference layout.tuple) (.integer 2) = some (.reference layout.types) ∧
    readSubscript state.heap (.reference layout.tuple) (.integer 3) = some (.reference layout.entries) := by
  simp [readSubscript, memory.tupleTyped, sourceLnfStateTuple]

@[expose] def SourceLnfStateFrame (before after : OwnedHeap) (layout : SourceLnfStateLayout) : Prop :=
  ∀ address token, (address,token) ∈ sourceLnfStateCells layout → after.heap address = before.heap address ∧ after.owners address = before.owners address

theorem sourceLnfStateFrame_trans {before middle after : OwnedHeap} {layout : SourceLnfStateLayout}
    (first : SourceLnfStateFrame before middle layout) (second : SourceLnfStateFrame middle after layout) : SourceLnfStateFrame before after layout := by
  intro address token member
  exact ⟨(second address token member).1.trans (first address token member).1,
    (second address token member).2.trans (first address token member).2⟩

theorem sourceLnfStateMemory_payloadFrame {before after : OwnedHeap} {layout : SourceLnfStateLayout}
    (memory : SourceLnfStateMemory before layout) (frame : SnapshotPayloadFrame before after) : SourceLnfStateFrame before after layout := by
  intro address token member
  have protectedCell : SnapshotPayloadRegion (.privateStorage token) := by
    simp [sourceLnfStateCells] at member
    rcases member with equal | equal | equal | equal | equal <;> rcases equal with ⟨rfl,rfl⟩ <;> simp [SnapshotPayloadRegion]
  exact frame address (.privateStorage token) (sourceLnfStateMemory_cells memory _ _ member) protectedCell

theorem sourceLnfStateMemory_afterFrame {before after : OwnedHeap} {layout : SourceLnfStateLayout}
    (memory : SourceLnfStateMemory before layout) (frame : SourceLnfStateFrame before after layout) : SourceLnfStateMemory after layout := by
  have counts := frame layout.counts 30 (by simp [sourceLnfStateCells])
  have headers := frame layout.headers 31 (by simp [sourceLnfStateCells])
  have types := frame layout.types 32 (by simp [sourceLnfStateCells])
  have entries := frame layout.entries 33 (by simp [sourceLnfStateCells])
  have tuple := frame layout.tuple 34 (by simp [sourceLnfStateCells])
  exact ⟨counts.2.trans memory.countsOwned, headers.2.trans memory.headersOwned,
    types.2.trans memory.typesOwned, entries.2.trans memory.entriesOwned, tuple.2.trans memory.tupleOwned,
    by simpa only [counts.1] using memory.countsTyped, by simpa only [headers.1] using memory.headersTyped,
    by simpa only [types.1] using memory.typesTyped, by simpa only [entries.1] using memory.entriesTyped,
    tuple.1.trans memory.tupleTyped⟩

theorem sourceLnfDictionaryView_write {before after : Heap} {receiver : Value} {key : Int} {value : Value} {address : Nat}
    (view : ∃ entries order, before address = some (.dictionary entries order))
    (run : dictionaryWrite before receiver key value = some after) : ∃ entries order, after address = some (.dictionary entries order) := by
  obtain ⟨entries, order, typed⟩ := view
  cases mutation : dictionaryWrite_dictionaryMutation run with
  | @change target oldEntries next oldOrder nextOrder targetRead =>
    by_cases same : address = target
    · subst address; exact ⟨next, nextOrder, replaceObject_at _ _ _⟩
    · exact ⟨entries, order, (replaceObject_other _ _ _ _ same).trans typed⟩

theorem sourceLnfStateMemory_dictionaryWrite {before : OwnedHeap} {after : Heap} {layout : SourceLnfStateLayout}
    {receiver : Value} {key : Int} {value : Value} (memory : SourceLnfStateMemory before layout)
    (run : dictionaryWrite before.heap receiver key value = some after) : SourceLnfStateMemory ⟨after,before.owners⟩ layout := by
  obtain ⟨values, counts⟩ := memory.countsTyped
  exact ⟨memory.countsOwned, memory.headersOwned, memory.typesOwned, memory.entriesOwned, memory.tupleOwned,
    ⟨values, (dictionaryWrite_array_frame counts run).trans counts⟩,
    sourceLnfDictionaryView_write memory.headersTyped run, sourceLnfDictionaryView_write memory.typesTyped run,
    sourceLnfDictionaryView_write memory.entriesTyped run,
    (dictionaryWrite_array_frame memory.tupleTyped run).trans memory.tupleTyped⟩

end LNF.Reducible.DfsD3
