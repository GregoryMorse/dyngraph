module

public import LNF.Reducible.SourceDfsMaintainedRestoreCopies

public section

/-! ALL six literal restore operations preserve graph-independent maintained
    provenance. Graph data is not read or certified before/after this restore.
    Parent/level/reverse owners are derived from the current constructed core. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem maintainedStorage_auxiliaryClear {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph address : Nat}
    {role : StorageRole}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners address = some role) (allowed : MaintainedAuxiliaryRole role)
    (run : dictionaryClear before.heap (.reference address) = some after) :
    MaintainedBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graph := by
  have actual := run
  cases typed : before.heap address <;> simp [dictionaryClear, typed] at run
  rename_i object
  cases object <;> try simp at run
  exact maintainedStorage_otherDictionary storage typed owned allowed (dictionaryClear_result typed actual)

theorem maintainedStorage_auxiliaryUpdate {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph target source : Nat}
    {role : StorageRole}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners target = some role) (allowed : MaintainedAuxiliaryRole role)
    (run : dictionaryUpdate before.heap (.reference target) (.reference source) = some after) :
    MaintainedBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graph := by
  have actual := run
  cases typed : before.heap target <;> simp [dictionaryUpdate, typed] at run
  rename_i object
  cases object <;> try simp at run
  cases sourceRead : before.heap source <;> simp [sourceRead] at run
  rename_i sourceObject
  cases sourceObject <;> try simp at run
  exact maintainedStorage_otherDictionary storage typed owned allowed (dictionaryUpdate_result typed sourceRead actual)

theorem sourceShallowRestore_maintained {before after : OwnedHeap} {tree children intervals reverse graph target source : Nat}
    {role : StorageRole}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners target = some role) (allowed : MaintainedAuxiliaryRole role)
    (run : SourceShallowDictionaryRestoreRun target source before after) :
    MaintainedBackendStorage after tree children intervals reverse graph := by
  cases run with
  | @restore cleared afterHeap clear update =>
    exact maintainedStorage_auxiliaryUpdate (before := ⟨cleared, before.owners⟩)
      (maintainedStorage_auxiliaryClear storage owned allowed clear) owned allowed update

theorem sourceOptionalLevelRestore_maintained {before after : OwnedHeap} {tree children intervals reverse graph : Nat} {source : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceOptionalLevelRestoreRun tree source before after) :
    MaintainedBackendStorage after tree children intervals reverse graph := by
  cases run with
  | skipped => exact storage
  | enabled field restore =>
    exact sourceShallowRestore_maintained storage
      (treeFieldRegistry_readOwner storage.core.fields (by decide) field) MaintainedAuxiliaryRole.level restore

theorem sourceDfsRestore_maintained {before after : OwnedHeap} {tree children intervals reverse graph childTemporary intervalTemporary : Nat}
    {snapshot : DfsRestoreInputs}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before after) :
    MaintainedBackendStorage after tree children intervals reverse graph := by
  cases run with
  | @restore childRestored parentRestored leveled intervalRestored finalState sliced parent rootChildren childField child parentField pred rootField roots level clock rev =>
    have childStorage := sourceCopiedChildRestore_maintained storage child
    have parentOwner := treeFieldRegistry_readOwner (role := .parentDictionary) childStorage.core.fields (by decide) parentField
    have parentStorage := sourceShallowRestore_maintained childStorage parentOwner MaintainedAuxiliaryRole.parent pred
    have rootStorage := maintainedStorage_array parentStorage (arraySliceAssign_mutation roots)
    have levelStorage := sourceOptionalLevelRestore_maintained rootStorage level
    have intervalStorage := sourceCopiedIntervalRestore_maintained levelStorage clock
    obtain ⟨events⟩ := intervalStorage.core.clock
    have same : reverse = events.reverseAddress := Value.reference.inj events.reverseReference
    have reverseOwner : intervalRestored.owners reverse = some .reverseDictionary := by simpa [same] using events.reverseOwned
    exact sourceShallowRestore_maintained intervalStorage reverseOwner MaintainedAuxiliaryRole.reverse rev

theorem sourceDfsRestore_allKeyGraphRegistry {before after : OwnedHeap} {tree children intervals reverse graph childTemporary intervalTemporary : Nat}
    {snapshot : DfsRestoreInputs}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before after) :
    GraphCellRegistry after graph := (sourceDfsRestore_maintained storage run).graph

theorem sourceDfsRestore_graphIndependentCore {before after : OwnedHeap} {tree children intervals reverse graph childTemporary intervalTemporary : Nat}
    {snapshot : DfsRestoreInputs}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before after) :
    BackendStorageCore after tree children intervals reverse := (sourceDfsRestore_maintained storage run).core

end LNF.Reducible.DfsD3
