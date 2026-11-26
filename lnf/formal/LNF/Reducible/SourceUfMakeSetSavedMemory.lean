module

public import LNF.Reducible.SourceUfMakeSetFrames
public import LNF.Reducible.SourceUfCaptureSavedMemory

public section

/-! Actual makeSet preserves captured snapshot objects. Its forest dictionary
    has private role 72 and changes; saved roles are separated from that role.
    Allocation/assignment derive old-owner retention, not an AFTER certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceOfflineDsuItemRun_oldOwners {before after : OwnedHeap} {key : Int} {item : Nat}
    (live : StorageLive before) (run : SourceOfflineDsuItemRun key item before after) :
    ∀ address role, before.owners address = some role → after.owners address = before.owners address := by
  cases run with
  | item allocate value parent rank =>
    intro address role owned
    rw [ownedTreeAttributeAssign_owners rank, ownedTreeAttributeAssign_owners parent,
      ownedTreeAttributeAssign_owners value]
    exact (allocateOwned_old_frame live owned allocate).2

theorem sourceUfMakeSetRun_privateExceptForest {before after : OwnedHeap} {self forest : Nat} {key : Int}
    (live : StorageLive before) (forestRead : sourceOfflineDsuForest before.heap self = some forest)
    (forestOwned : before.owners forest = some (.privateStorage 72))
    (run : SourceUfMakeSetRun self key before after) :
    ∀ address token, token ≠ 72 → before.owners address = some (.privateStorage token) →
      after.heap address = before.heap address ∧ after.owners address = before.owners address := by
  intro address token different owned
  obtain ⟨object, typed⟩ := live _ _ owned
  have separate := storage_roles_separate before.owners address forest
    (.privateStorage token) (.privateStorage 72) owned forestOwned
    (by intro same; exact different (StorageRole.privateStorage.inj same))
  have notForest : sourceOfflineDsuForest before.heap self ≠ some address := by
    rw [forestRead]
    intro same
    exact separate (Option.some.inj same).symm
  refine ⟨sourceUfMakeSetRun_existingFrame typed notForest run, ?_⟩
  cases run with
  | present => rfl
  | insert beforeRead absent makeItem actualRead write =>
    exact sourceOfflineDsuItemRun_oldOwners live makeItem _ _ owned

theorem sourceUfMakeSetRun_arrayRegistry {before after : OwnedHeap}
    {self forest dictionary dictionaryToken cellToken : Nat} {key : Int}
    (live : StorageLive before) (forestRead : sourceOfflineDsuForest before.heap self = some forest)
    (forestOwned : before.owners forest = some (.privateStorage 72))
    (run : SourceUfMakeSetRun self key before after)
    (registry : ArrayCellRegistry before dictionary (fun _ => .privateStorage cellToken))
    (owned : before.owners dictionary = some (.privateStorage dictionaryToken))
    (dictionaryDifferent : dictionaryToken ≠ 72) (cellDifferent : cellToken ≠ 72) :
    ArrayCellRegistry after dictionary (fun _ => .privateStorage cellToken) := by
  have frame := sourceUfMakeSetRun_privateExceptForest live forestRead forestOwned run
  obtain ⟨entries, order, typed⟩ := registry.typed
  have dictFrame := frame _ _ dictionaryDifferent owned
  refine ⟨⟨entries, order, dictFrame.1.trans typed⟩, ?_⟩
  intro node value read
  have old : readSubscript before.heap (.reference dictionary) (.integer node) = some value := by
    simpa [readSubscript, dictFrame.1] using read
  obtain ⟨cell, values, reference, cellOwned, array⟩ := registry.cells _ _ old
  have cellFrame := frame _ _ cellDifferent cellOwned
  exact ⟨cell, values, reference, cellFrame.2.trans cellOwned, cellFrame.1.trans array⟩

theorem sourceUfMakeSetRun_savedMemoryFrame {before after : OwnedHeap}
    {self forest : Nat} {key : Int} {saved : UfInsertionSaved}
    (live : StorageLive before) (forestRead : sourceOfflineDsuForest before.heap self = some forest)
    (forestOwned : before.owners forest = some (.privateStorage 72))
    (memory : UfInsertionSavedMemory before saved)
    (run : SourceUfMakeSetRun self key before after) : UfInsertionSavedMemory after saved := by
  have frame := sourceUfMakeSetRun_privateExceptForest live forestRead forestOwned run
  have level : SnapshotLevelOwned after.owners saved.dfs.level := by
    have original := memory.dfs.levelOwned
    cases value : saved.dfs.level <;> simp [SnapshotLevelOwned, value] at original ⊢
    exact (frame _ 30 (by decide) original).2.trans original
  refine ⟨⟨(frame _ 7 (by decide) memory.dfs.childrenOwned).2.trans memory.dfs.childrenOwned,
    sourceUfMakeSetRun_arrayRegistry live forestRead forestOwned run memory.dfs.childCells
      memory.dfs.childrenOwned (by decide) (by decide),
    (frame _ 30 (by decide) memory.dfs.parentsOwned).2.trans memory.dfs.parentsOwned,
    (frame _ 31 (by decide) memory.dfs.rootsOwned).2.trans memory.dfs.rootsOwned, level,
    (frame _ 7 (by decide) memory.dfs.intervalsOwned).2.trans memory.dfs.intervalsOwned,
    sourceUfMakeSetRun_arrayRegistry live forestRead forestOwned run memory.dfs.intervalCells
      memory.dfs.intervalsOwned (by decide) (by decide),
    (frame _ 30 (by decide) memory.dfs.reverseOwned).2.trans memory.dfs.reverseOwned⟩,
    (frame _ 30 (by decide) memory.childRowsOwned).2.trans memory.childRowsOwned,
    (frame _ 30 (by decide) memory.intervalRowsOwned).2.trans memory.intervalRowsOwned⟩

end LNF.Reducible.DfsD3
