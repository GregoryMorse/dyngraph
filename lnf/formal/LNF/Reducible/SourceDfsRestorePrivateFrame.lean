module

public import LNF.Reducible.SourceDfsSnapshotHistory

public section

/-! Actual restore preserves EVERY previously owned private object, including
    saved snapshots. Each mutation receiver owner comes from constructed
    CURRENT storage/field reads; fresh comprehension is separately framed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem restoreClear_privateFrame {before : OwnedHeap} {after : Heap} {target : Nat} {role : StorageRole}
    (owned : before.owners target = some role) (nonPrivate : ∀ token, .privateStorage token ≠ role)
    (run : dictionaryClear before.heap (.reference target) = some after) : PrivateStorageFrame before ⟨after, before.owners⟩ := by
  obtain ⟨entries, order, typed⟩ := snapshotDictionaryClear_beforeType run
  exact privateStorageFrame_ofRole (dictionaryClear_roleFrame typed owned run) nonPrivate

theorem restoreUpdate_privateFrame {before : OwnedHeap} {after : Heap} {target source : Nat} {role : StorageRole}
    (owned : before.owners target = some role) (nonPrivate : ∀ token, .privateStorage token ≠ role)
    (run : dictionaryUpdate before.heap (.reference target) (.reference source) = some after) : PrivateStorageFrame before ⟨after, before.owners⟩ := by
  have actual := run
  cases targetTyped : before.heap target <;> simp [dictionaryUpdate, targetTyped] at run
  rename_i object
  cases object <;> try simp at run
  cases sourceTyped : before.heap source <;> simp [sourceTyped] at run
  rename_i sourceObject
  cases sourceObject <;> try simp at run
  exact privateStorageFrame_ofRole (dictionaryUpdate_roleFrame targetTyped sourceTyped owned actual) nonPrivate

theorem restoreSlice_privateFrame {before : OwnedHeap} {after : Heap} {target source : Nat} {role : StorageRole}
    (owned : before.owners target = some role) (nonPrivate : ∀ token, .privateStorage token ≠ role)
    (run : arraySliceAssign before.heap (.reference target) (.reference source) = some after) : PrivateStorageFrame before ⟨after, before.owners⟩ := by
  cases targetTyped : before.heap target <;> simp [arraySliceAssign, targetTyped] at run
  rename_i object
  cases object <;> try simp at run
  cases sourceTyped : before.heap source <;> simp [sourceTyped] at run
  rename_i sourceObject
  cases sourceObject <;> try simp at run
  rw [← run]
  exact privateStorageFrame_ofRole (replaceOwned_roleFrame _ owned) nonPrivate

theorem snapshotComprehension_privateFrame {before after : OwnedHeap} {tree children intervals reverse graph source temporary : Nat}
    {family : Int → StorageRole} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceListComprehensionRun source temporary family before after) : PrivateStorageFrame before after := by
  intro address token owned
  obtain ⟨object, typed⟩ := storage.core.live address (.privateStorage token) owned
  have history := snapshotComprehension_history storage run
  exact ⟨sourceListComprehension_existingFrame run address object typed,
    (maintainedHistory_oldOwners storage history address _ owned).trans owned.symm⟩

theorem sourceCopiedChildRestore_privateFrame {before after : OwnedHeap} {tree children intervals reverse graph source temporary : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceCopiedDictionaryRestoreRun children source temporary StorageRole.childList before after) : PrivateStorageFrame before after := by
  cases run with
  | @restore cleared copied afterHeap clear copy update =>
    have first := restoreClear_privateFrame (childRegistry_dictionaryOwned storage.core.children) (by intro token; simp) clear
    have clearStorage := maintainedStorage_childClear storage clear
    have second := snapshotComprehension_privateFrame clearStorage copy
    have copyStorage := (sourceListComprehension_maintained clearStorage copy).1
    have third := restoreUpdate_privateFrame (childRegistry_dictionaryOwned copyStorage.core.children) (by intro token; simp) update
    exact privateStorageFrame_trans first (privateStorageFrame_trans second third)

theorem sourceCopiedIntervalRestore_privateFrame {before after : OwnedHeap} {tree children intervals reverse graph source temporary : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceCopiedDictionaryRestoreRun intervals source temporary StorageRole.intervalList before after) : PrivateStorageFrame before after := by
  cases run with
  | @restore cleared copied afterHeap clear copy update =>
    obtain ⟨clock⟩ := storage.core.clock
    have oldOwner : before.owners intervals = some .intervalDictionary := by
      have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
      simpa [same] using clock.intervalOwned
    have first := restoreClear_privateFrame oldOwner (by intro token; simp) clear
    have clearStorage := maintainedStorage_intervalClear storage clear
    have second := snapshotComprehension_privateFrame clearStorage copy
    have currentOwner := maintainedHistory_oldOwners clearStorage (snapshotComprehension_history clearStorage copy) intervals _ oldOwner
    have third := restoreUpdate_privateFrame currentOwner (by intro token; simp) update
    exact privateStorageFrame_trans first (privateStorageFrame_trans second third)

theorem sourceShallowRestore_privateFrame {before after : OwnedHeap} {target source : Nat} {role : StorageRole}
    (owned : before.owners target = some role) (nonPrivate : ∀ token, .privateStorage token ≠ role)
    (run : SourceShallowDictionaryRestoreRun target source before after) : PrivateStorageFrame before after := by
  cases run with
  | restore clear update =>
    exact privateStorageFrame_trans (restoreClear_privateFrame owned nonPrivate clear) (restoreUpdate_privateFrame owned nonPrivate update)

theorem sourceOptionalLevelRestore_privateFrame {before after : OwnedHeap} {tree children intervals reverse graph : Nat} {source : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceOptionalLevelRestoreRun tree source before after) : PrivateStorageFrame before after := by
  cases run with
  | skipped => exact fun _ _ _ => ⟨rfl, rfl⟩
  | enabled field restore =>
    exact sourceShallowRestore_privateFrame (treeFieldRegistry_readOwner (role := .levelDictionary) storage.core.fields (by decide) field)
      (by intro token; simp) restore

theorem sourceDfsRestore_privateFrame {before after : OwnedHeap} {tree children intervals reverse graph childTemporary intervalTemporary : Nat}
    {snapshot : DfsRestoreInputs} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before after) :
    PrivateStorageFrame before after := by
  cases run with
  | @restore childRestored parentRestored leveled intervalRestored finalState sliced parent rootChildren childField child parentField pred rootField roots level clock rev =>
    have h1 := sourceCopiedChildRestore_privateFrame storage child
    have s1 := sourceCopiedChildRestore_maintained storage child
    have parentOwner := treeFieldRegistry_readOwner (role := .parentDictionary) s1.core.fields (by decide) parentField
    have h2 := sourceShallowRestore_privateFrame parentOwner (by intro token; simp) pred
    have s2 := sourceShallowRestore_maintained s1 parentOwner MaintainedAuxiliaryRole.parent pred
    have rootOwner := treeFieldRegistry_readOwner (role := .rootChildren) s2.core.fields (by decide) rootField
    have h3 := restoreSlice_privateFrame rootOwner (by intro token; simp) roots
    have s3 := maintainedStorage_array s2 (arraySliceAssign_mutation roots)
    have h4 := sourceOptionalLevelRestore_privateFrame s3 level
    have s4 := sourceOptionalLevelRestore_maintained s3 level
    have h5 := sourceCopiedIntervalRestore_privateFrame s4 clock
    have s5 := sourceCopiedIntervalRestore_maintained s4 clock
    obtain ⟨events⟩ := s5.core.clock
    have reverseOwner : intervalRestored.owners reverse = some .reverseDictionary := by
      have same : reverse = events.reverseAddress := Value.reference.inj events.reverseReference
      simpa [same] using events.reverseOwned
    have h6 := sourceShallowRestore_privateFrame reverseOwner (by intro token; simp) rev
    exact privateStorageFrame_trans h1 (privateStorageFrame_trans h2 (privateStorageFrame_trans h3
      (privateStorageFrame_trans h4 (privateStorageFrame_trans h5 h6))))

end LNF.Reducible.DfsD3
