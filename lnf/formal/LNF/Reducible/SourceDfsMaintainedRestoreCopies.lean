module

public import LNF.Reducible.SourceDfsMaintainedOuter

public section

/-! Literal copied restore preserves the ALL-key graph registry and the
    graph-independent Tree/clock core. No graph universe, current graph payload
    or after-state certificate is needed during clear/comprehension/update. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem maintainedStorage_childClear {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : dictionaryClear before.heap (.reference children) = some after) :
    MaintainedBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graph := by
  obtain ⟨address, entries, order, reference, typed, owned⟩ := storage.core.children.dictionary
  have frame := dictionaryClear_roleFrame typed owned (by simpa [reference] using run)
  obtain ⟨fields, live⟩ := treeFieldRegistry_dictionary storage.core.fields (dictionaryClear_mutation run)
  obtain ⟨clock⟩ := storage.core.clock
  exact ⟨⟨live storage.core.live, fields, childRegistry_afterClear storage.core.children run,
      ⟨timestampStorage_afterRoleFrame clock frame (by simp)⟩⟩,
    graphRegistry_roleFrame storage.graph frame (by simp [graphDictionaryRole]) (by simp [graphSuccessorRole])⟩

theorem maintainedStorage_intervalClear {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : dictionaryClear before.heap (.reference intervals) = some after) :
    MaintainedBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graph := by
  obtain ⟨clock⟩ := storage.core.clock
  have frame := dictionaryClear_roleFrame clock.intervalHeap clock.intervalOwned
    (by simpa [clock.intervalReference] using run)
  obtain ⟨fields, live⟩ := treeFieldRegistry_dictionary storage.core.fields (dictionaryClear_mutation run)
  exact ⟨⟨live storage.core.live, fields, childRegistry_afterRole storage.core.children frame (by simp) (by intro key; simp),
      ⟨timestampStorage_afterClear clock run⟩⟩,
    graphRegistry_roleFrame storage.graph frame (by simp [graphDictionaryRole]) (by simp [graphSuccessorRole])⟩

theorem maintainedStorage_temporaryCopy {before after : OwnedHeap} {tree children intervals reverse graph temporary : Nat}
    {source : Value} {key : Int} {address : Nat} {role : StorageRole}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : ∃ entries order, before.heap temporary = some (.dictionary entries order))
    (owned : before.owners temporary = some restoreTemporaryRole)
    (run : OwnedArrayCopyStoreRun before source (.reference temporary) key address role after) :
    MaintainedBackendStorage after tree children intervals reverse graph ∧ after.owners temporary = some restoreTemporaryRole := by
  cases run with
  | copy reference read allocate assign =>
    have next := maintainedStorage_allocate storage allocate
    obtain ⟨entries, order, dictionary⟩ := dictionaryType_allocate typed allocate
    have nextOwner := (allocateOwned_old_frame storage.core.live owned allocate).2.trans owned
    exact ⟨maintainedStorage_otherWrite next dictionary nextOwner
      (by exact .auxiliary (by decide) (by decide)) assign, nextOwner⟩

theorem dictionaryListCopyLoop_maintained {before after : OwnedHeap} {tree children intervals reverse graph source temporary : Nat}
    {family : Int → StorageRole} {keys : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (registry : ArrayCellRegistry before temporary family) (owned : before.owners temporary = some restoreTemporaryRole)
    (run : DictionaryListCopyLoop source temporary family keys before after) :
    MaintainedBackendStorage after tree children intervals reverse graph ∧
      ArrayCellRegistry after temporary family ∧ after.owners temporary = some restoreTemporaryRole := by
  induction run with
  | done => exact ⟨storage, registry, owned⟩
  | step item copy tail ih =>
    obtain ⟨next, nextOwner⟩ := maintainedStorage_temporaryCopy storage registry.typed owned copy
    exact ih next (arrayCellRegistry_copyStore storage.core.live registry copy) nextOwner

theorem sourceListComprehension_maintained {before after : OwnedHeap} {tree children intervals reverse graph source temporary : Nat}
    {family : Int → StorageRole}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceListComprehensionRun source temporary family before after) :
    MaintainedBackendStorage after tree children intervals reverse graph ∧
      ArrayCellRegistry after temporary family ∧ after.owners temporary = some restoreTemporaryRole := by
  cases run with
  | build items allocate loop =>
    exact dictionaryListCopyLoop_maintained (maintainedStorage_allocate storage allocate)
      (arrayCellRegistry_empty allocate) (allocateOwned_new_role allocate).1 loop

theorem maintainedStorage_childUpdate {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph source : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (copies : ArrayCellRegistry before source StorageRole.childList)
    (run : dictionaryUpdate before.heap (.reference children) (.reference source) = some after) :
    MaintainedBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graph := by
  obtain ⟨address, entries, order, reference, typed, owned⟩ := storage.core.children.dictionary
  have same : children = address := Value.reference.inj reference
  obtain ⟨sourceEntries, sourceOrder, sourceRead⟩ := copies.typed
  have frame := dictionaryUpdate_roleFrame (by simpa [same] using typed) sourceRead
    (by simpa [same] using owned) run
  obtain ⟨fields, live⟩ := treeFieldRegistry_dictionary storage.core.fields (dictionaryUpdate_dictionaryMutation run)
  obtain ⟨clock⟩ := storage.core.clock
  exact ⟨⟨live storage.core.live, fields, childRegistry_afterUpdate storage.core.children copies run,
      ⟨timestampStorage_afterRoleFrame clock frame (by simp)⟩⟩,
    graphRegistry_roleFrame storage.graph frame (by simp [graphDictionaryRole]) (by simp [graphSuccessorRole])⟩

theorem maintainedStorage_intervalUpdate {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph source : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (copies : ArrayCellRegistry before source StorageRole.intervalList)
    (run : dictionaryUpdate before.heap (.reference intervals) (.reference source) = some after) :
    MaintainedBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graph := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  obtain ⟨entries, order, sourceRead⟩ := copies.typed
  have frame := dictionaryUpdate_roleFrame (by simpa [same] using clock.intervalHeap) sourceRead
    (by simpa [same] using clock.intervalOwned) run
  obtain ⟨fields, live⟩ := treeFieldRegistry_dictionary storage.core.fields (dictionaryUpdate_dictionaryMutation run)
  exact ⟨⟨live storage.core.live, fields, childRegistry_afterRole storage.core.children frame (by simp) (by intro node; simp),
      timestampStorage_afterUpdate clock copies run⟩,
    graphRegistry_roleFrame storage.graph frame (by simp [graphDictionaryRole]) (by simp [graphSuccessorRole])⟩

theorem sourceCopiedChildRestore_maintained {before after : OwnedHeap} {tree children intervals reverse graph source temporary : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceCopiedDictionaryRestoreRun children source temporary StorageRole.childList before after) :
    MaintainedBackendStorage after tree children intervals reverse graph := by
  cases run with
  | restore clear copy update =>
    obtain ⟨copied, registry, owned⟩ := sourceListComprehension_maintained (maintainedStorage_childClear storage clear) copy
    exact maintainedStorage_childUpdate copied registry update

theorem sourceCopiedIntervalRestore_maintained {before after : OwnedHeap} {tree children intervals reverse graph source temporary : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceCopiedDictionaryRestoreRun intervals source temporary StorageRole.intervalList before after) :
    MaintainedBackendStorage after tree children intervals reverse graph := by
  cases run with
  | restore clear copy update =>
    obtain ⟨copied, registry, owned⟩ := sourceListComprehension_maintained (maintainedStorage_intervalClear storage clear) copy
    exact maintainedStorage_intervalUpdate copied registry update

end LNF.Reducible.DfsD3
