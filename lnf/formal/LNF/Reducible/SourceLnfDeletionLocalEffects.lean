module

public import LNF.Reducible.SourceCallerGraphDomainHistory

public section

/-! Finite source dependency of deletion's mutable curloops/checked/work sets.
    Logical allocation roles are derived by callers; private source writes
    preserve all backend fields and LNF entries/tuple. No runtime layer. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SourceLnfDeletionRegion : StorageRole → Prop
  | .privateStorage token => token ≠ 30 ∧ token ≠ 31 ∧ token ≠ 32 ∧ token < 70
  | _ => True

@[expose] def SourceLnfDeletionFrame (before after : OwnedHeap) : Prop := StoredRegionFrame before after SourceLnfDeletionRegion

theorem sourceLnfDeletionFrame_trans {before middle after : OwnedHeap}
    (first : SourceLnfDeletionFrame before middle) (second : SourceLnfDeletionFrame middle after) : SourceLnfDeletionFrame before after :=
  storedRegionFrame_trans first second

theorem sourceLnfOutsideFrame_deletion {before after : OwnedHeap} (frame : SourceLnfOutsideFrame before after) : SourceLnfDeletionFrame before after := by
  intro address role owned member
  apply frame address role owned
  cases role <;> simp_all [SourceLnfDeletionRegion,SourceLnfOutsideRegion]

theorem sourceLnfDeletionFrame_graph {before after : OwnedHeap} (frame : SourceLnfDeletionFrame before after) : GraphPayloadFrame before after := by
  intro address role owned member
  cases role <;> simp [GraphPayloadRegion] at member
  rename_i token
  rcases member with rfl | rfl <;> exact frame _ _ owned (by simp [SourceLnfDeletionRegion])

theorem sourceLnfDeletionPrivate_lnfFrame {before : OwnedHeap} {after : Heap} {layout : SourceLnfStateLayout} {token : Nat}
    (memory : SourceLnfStateMemory before layout) (large : 70 ≤ token)
    (frame : RoleHeapFrame before.owners before.heap after (.privateStorage token)) : SourceLnfStateFrame before ⟨after,before.owners⟩ layout := by
  intro address field member
  have different : .privateStorage field ≠ StorageRole.privateStorage token := by
    simp [sourceLnfStateCells] at member
    rcases member with equal | equal | equal | equal | equal <;> rcases equal with ⟨rfl,rfl⟩ <;>
      simp only [ne_eq,StorageRole.privateStorage.injEq] <;> omega
  exact ⟨frame _ _ (sourceLnfStateMemory_cells memory _ _ member) different,rfl⟩

theorem sourceLnfDeletionPrivate_dictionary {before : OwnedHeap} {after : Heap} {layout : SourceLnfStateLayout}
    {tree children intervals reverse succ pred address token : Nat} {key : Int} {value : Value}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred) (memory : SourceLnfStateMemory before layout)
    (owned : before.owners address = some (.privateStorage token)) (large : 70 ≤ token)
    (run : dictionaryWrite before.heap (.reference address) key value = some after) :
    CallerGraphStorage ⟨after,before.owners⟩ tree children intervals reverse succ pred ∧ SourceLnfStateMemory ⟨after,before.owners⟩ layout ∧
      SourceLnfDeletionFrame before ⟨after,before.owners⟩ := by
  obtain ⟨entries,order,typed⟩ := dictionaryWrite_beforeType run
  have frame := dictionaryWrite_roleFrame typed owned run
  have graphDifferent : graphDictionaryRole ≠ StorageRole.privateStorage token := by simp only [graphDictionaryRole,ne_eq,StorageRole.privateStorage.injEq]; omega
  have setDifferent : graphSuccessorRole ≠ StorageRole.privateStorage token := by simp only [graphSuccessorRole,ne_eq,StorageRole.privateStorage.injEq]; omega
  refine ⟨⟨backendCore_otherDictionary storage.core typed owned (by simp) (by intro key; simp) (by simp)
      (by simpa [dictionaryWrite,typed] using run.symm),
    graphRegistry_roleFrame storage.successors frame graphDifferent setDifferent,
    graphRegistry_roleFrame storage.predecessors frame graphDifferent setDifferent⟩,
    sourceLnfStateMemory_afterFrame memory (sourceLnfDeletionPrivate_lnfFrame memory large frame),?_⟩
  exact storedRegionFrame_ofRole frame (by intro role member same; subst role; simp only [SourceLnfDeletionRegion] at member; omega)

theorem sourceLnfDeletionPrivate_set {before : OwnedHeap} {after : Heap} {layout : SourceLnfStateLayout}
    {tree children intervals reverse succ pred address token : Nat} {method : NativeGraphSetMethod} {value : Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred) (memory : SourceLnfStateMemory before layout)
    (owned : before.owners address = some (.privateStorage token)) (large : 70 ≤ token)
    (run : SourceNativeGraphSetRun method before.heap (.reference address) value after) :
    CallerGraphStorage ⟨after,before.owners⟩ tree children intervals reverse succ pred ∧ SourceLnfStateMemory ⟨after,before.owners⟩ layout ∧
      SourceLnfDeletionFrame before ⟨after,before.owners⟩ := by
  have frame : RoleHeapFrame before.owners before.heap after (.privateStorage token) := by
    intro location role locationOwned different
    have notAddress : location ≠ address := storage_roles_separate before.owners location address role (.privateStorage token) locationOwned owned different
    exact sourceNativeGraphSetRun_addressFrame notAddress run
  have core : BackendStorageCore ⟨after,before.owners⟩ tree children intervals reverse := by
    rcases sourceNativeGraphSetRun_primitive run with same | mutation
    · rw [same]; exact storage.core
    · exact backendCore_set storage.core mutation
  have graphDifferent : graphDictionaryRole ≠ StorageRole.privateStorage token := by simp only [graphDictionaryRole,ne_eq,StorageRole.privateStorage.injEq]; omega
  have setDifferent : graphSuccessorRole ≠ StorageRole.privateStorage token := by simp only [graphSuccessorRole,ne_eq,StorageRole.privateStorage.injEq]; omega
  refine ⟨⟨core,graphRegistry_roleFrame storage.successors frame graphDifferent setDifferent,
    graphRegistry_roleFrame storage.predecessors frame graphDifferent setDifferent⟩,
    sourceLnfStateMemory_afterFrame memory (sourceLnfDeletionPrivate_lnfFrame memory large frame),?_⟩
  exact storedRegionFrame_ofRole frame (by intro role member same; subst role; simp only [SourceLnfDeletionRegion] at member; omega)

theorem sourceLnfDeletion_allocate {before after : OwnedHeap} {layout : SourceLnfStateLayout}
    {tree children intervals reverse succ pred address token : Nat} {object : Object}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred) (memory : SourceLnfStateMemory before layout)
    (run : allocateOwned before address (.privateStorage token) object = some after) :
    CallerGraphStorage after tree children intervals reverse succ pred ∧ SourceLnfStateMemory after layout ∧ SourceLnfDeletionFrame before after := by
  have allFrame : StoredRegionFrame before after (fun _ => True) := fun _ _ owned _ => allocateOwned_old_frame storage.core.live owned run
  have result := sourceLnfOriginalEffects_currentMetadata storage memory (allocateOwned_existingObjects run) (.allocate run (.done _))
  exact ⟨result.1,result.2.1,fun _ _ owned member => allFrame _ _ owned trivial⟩

end LNF.Reducible.DfsD3
