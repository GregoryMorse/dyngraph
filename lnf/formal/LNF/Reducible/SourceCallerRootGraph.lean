module

public import LNF.Reducible.SourceCallerDfsTuple

public section

/-! Literal {root:set()}: allocate its RHS set, then its singleton dictionary.
    No fabricated empty-dictionary write or prior graph registry is used. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceCallerRootGraphEntries (root : Int) (cell : Nat) : Int → Option Value :=
  fun key => if key = root then some (.reference cell) else none

structure SourceCallerRootGraphMemory (state : OwnedHeap) (root : Int) (dictionary cell : Nat) : Prop where
  dictionaryOwned : state.owners dictionary = some graphDictionaryRole
  cellOwned : state.owners cell = some graphSuccessorRole
  dictionaryTyped : state.heap dictionary = some (.dictionary (sourceCallerRootGraphEntries root cell) [root])
  cellTyped : state.heap cell = some (.set [])

inductive SourceCallerRootGraphRun (root : Int) (dictionary cell : Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | construct {listed after : OwnedHeap}
      (set : allocateOwned before cell graphSuccessorRole (.set []) = some listed)
      (allocateDictionary : allocateOwned listed dictionary graphDictionaryRole
        (.dictionary (sourceCallerRootGraphEntries root cell) [root]) = some after) :
      SourceCallerRootGraphRun root dictionary cell before after

theorem sourceCallerRootGraphRun_memory {before after : OwnedHeap} {root : Int} {dictionary cell : Nat}
    (live : StorageLive before) (run : SourceCallerRootGraphRun root dictionary cell before after) :
    SourceCallerRootGraphMemory after root dictionary cell := by
  cases run with
  | construct set dictionary =>
    have allocated := allocateOwned_new_role set
    have kept := allocateOwned_old_frame (allocateOwned_live live set) allocated.1 dictionary
    have returned := allocateOwned_new_role dictionary
    exact ⟨returned.1,kept.2.trans allocated.1,returned.2,kept.1.trans allocated.2⟩

theorem sourceCallerRootGraphMemory_registry {state : OwnedHeap} {root : Int} {dictionary cell : Nat}
    (memory : SourceCallerRootGraphMemory state root dictionary cell) : GraphCellRegistry state dictionary := by
  refine ⟨memory.dictionaryOwned,⟨_,[root],memory.dictionaryTyped⟩,?_⟩
  intro key value read
  by_cases same : key = root
  · have reference : .reference cell = value := by
      simpa [readSubscript,memory.dictionaryTyped,sourceCallerRootGraphEntries,same] using read
    exact ⟨cell,[],reference.symm,memory.cellOwned,memory.cellTyped⟩
  · simp [readSubscript,memory.dictionaryTyped,sourceCallerRootGraphEntries,same] at read

theorem sourceCallerRootGraphMemory_allocate {before after : OwnedHeap} {root : Int} {dictionary cell address : Nat}
    {role : StorageRole} {object : Object} (live : StorageLive before)
    (memory : SourceCallerRootGraphMemory before root dictionary cell)
    (run : allocateOwned before address role object = some after) : SourceCallerRootGraphMemory after root dictionary cell := by
  have dictFrame := allocateOwned_old_frame live memory.dictionaryOwned run
  have cellFrame := allocateOwned_old_frame live memory.cellOwned run
  exact ⟨dictFrame.2.trans memory.dictionaryOwned,cellFrame.2.trans memory.cellOwned,
    dictFrame.1.trans memory.dictionaryTyped,cellFrame.1.trans memory.cellTyped⟩

theorem sourceCallerRootGraphMemory_rootRead {state : OwnedHeap} {root : Int} {dictionary cell : Nat}
    (memory : SourceCallerRootGraphMemory state root dictionary cell) :
    readSubscript state.heap (.reference dictionary) (.integer root) = some (.reference cell) := by
  simp [readSubscript,memory.dictionaryTyped,sourceCallerRootGraphEntries]

theorem sourceCallerRootGraphRun_core {before after : OwnedHeap} {tree children intervals reverse dictionary cell : Nat} {root : Int}
    (core : BackendStorageCore before tree children intervals reverse)
    (run : SourceCallerRootGraphRun root dictionary cell before after) : BackendStorageCore after tree children intervals reverse := by
  cases run with
  | construct set dictionary => exact backendCore_allocate (backendCore_allocate core set) dictionary

theorem sourceCallerRootGraphRun_payloadFrame {before after : OwnedHeap} {dictionary cell : Nat} {root : Int}
    (live : StorageLive before) (run : SourceCallerRootGraphRun root dictionary cell before after) : SnapshotPayloadFrame before after := by
  cases run with
  | construct set dictionary =>
    exact snapshotPayloadFrame_trans (snapshotPayloadFrame_allocate live set)
      (snapshotPayloadFrame_allocate (allocateOwned_live live set) dictionary)

theorem sourceCallerRootGraphRun_otherMemory {before after : OwnedHeap} {dictionary cell oldDictionary oldCell : Nat} {root oldRoot : Int}
    (live : StorageLive before) (memory : SourceCallerRootGraphMemory before oldRoot oldDictionary oldCell)
    (run : SourceCallerRootGraphRun root dictionary cell before after) : SourceCallerRootGraphMemory after oldRoot oldDictionary oldCell := by
  cases run with
  | construct set dictionary =>
    exact sourceCallerRootGraphMemory_allocate (allocateOwned_live live set)
      (sourceCallerRootGraphMemory_allocate live memory set) dictionary

theorem sourceCallerRootGraphRun_fresh {before after : OwnedHeap} {dictionary cell : Nat} {root : Int}
    (run : SourceCallerRootGraphRun root dictionary cell before after) :
    before.heap cell = none ∧ before.heap dictionary = none := by
  cases run with
  | construct set dictionary =>
    exact ⟨allocateOwned_fresh set,sourceAllocation_originalFresh (allocateOwned_existingObjects set) dictionary⟩

theorem sourceCallerRootGraphRun_beforeNonalias {before after : OwnedHeap} {dictionary cell original : Nat} {root : Int} {object : Object}
    (run : SourceCallerRootGraphRun root dictionary cell before after) (typed : before.heap original = some object) :
    cell ≠ original ∧ dictionary ≠ original := by
  obtain ⟨cellFresh,dictionaryFresh⟩ := sourceCallerRootGraphRun_fresh run
  constructor
  · intro same
    rw [same,typed] at cellFresh
    cases cellFresh
  · intro same
    rw [same,typed] at dictionaryFresh
    cases dictionaryFresh

end LNF.Reducible.DfsD3
