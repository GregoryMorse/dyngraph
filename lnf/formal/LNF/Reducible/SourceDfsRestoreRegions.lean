module

public import LNF.Reducible.SourceDfsSnapshotProtectedContents

public section

/-! Restore steps preserve earlier restored regions through ACTUAL receiver
    owners and source operations. Region frames are derived outputs, never
    after-state certificates supplied to the complete restore theorem. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def StoredRegionFrame (before after : OwnedHeap) (region : StorageRole → Prop) : Prop :=
  ∀ address role, before.owners address = some role → region role →
    after.heap address = before.heap address ∧ after.owners address = before.owners address

theorem storedRegionFrame_trans {before middle after : OwnedHeap} {region : StorageRole → Prop}
    (first : StoredRegionFrame before middle region) (second : StoredRegionFrame middle after region) : StoredRegionFrame before after region := by
  intro address role owned member
  have one := first address role owned member
  have two := second address role (one.2.trans owned) member
  exact ⟨two.1.trans one.1, two.2.trans one.2⟩

theorem storedRegionFrame_ofRole {before : OwnedHeap} {after : Heap} {region : StorageRole → Prop} {mutated : StorageRole}
    (frame : RoleHeapFrame before.owners before.heap after mutated)
    (different : ∀ role, region role → role ≠ mutated) : StoredRegionFrame before ⟨after, before.owners⟩ region :=
  fun address role owned member => ⟨frame address role owned (different role member), rfl⟩

theorem restoreClear_region {before : OwnedHeap} {after : Heap} {target : Nat} {role : StorageRole} {region : StorageRole → Prop}
    (owned : before.owners target = some role) (different : ∀ other, region other → other ≠ role)
    (run : dictionaryClear before.heap (.reference target) = some after) : StoredRegionFrame before ⟨after, before.owners⟩ region := by
  obtain ⟨entries, order, typed⟩ := snapshotDictionaryClear_beforeType run
  exact storedRegionFrame_ofRole (dictionaryClear_roleFrame typed owned run) different

theorem restoreUpdate_region {before : OwnedHeap} {after : Heap} {target source : Nat} {role : StorageRole} {region : StorageRole → Prop}
    (owned : before.owners target = some role) (different : ∀ other, region other → other ≠ role)
    (run : dictionaryUpdate before.heap (.reference target) (.reference source) = some after) : StoredRegionFrame before ⟨after, before.owners⟩ region := by
  have actual := run
  cases targetTyped : before.heap target <;> simp [dictionaryUpdate, targetTyped] at run
  rename_i object
  cases object <;> try simp at run
  cases sourceTyped : before.heap source <;> simp [sourceTyped] at run
  rename_i sourceObject
  cases sourceObject <;> try simp at run
  exact storedRegionFrame_ofRole (dictionaryUpdate_roleFrame targetTyped sourceTyped owned actual) different

theorem restoreSlice_region {before : OwnedHeap} {after : Heap} {target source : Nat} {role : StorageRole} {region : StorageRole → Prop}
    (owned : before.owners target = some role) (different : ∀ other, region other → other ≠ role)
    (run : arraySliceAssign before.heap (.reference target) (.reference source) = some after) : StoredRegionFrame before ⟨after, before.owners⟩ region := by
  cases targetTyped : before.heap target <;> simp [arraySliceAssign, targetTyped] at run
  rename_i object
  cases object <;> try simp at run
  cases sourceTyped : before.heap source <;> simp [sourceTyped] at run
  rename_i sourceObject
  cases sourceObject <;> try simp at run
  rw [← run]
  exact storedRegionFrame_ofRole (replaceOwned_roleFrame _ owned) different

theorem snapshotComprehension_region {before after : OwnedHeap} {tree children intervals reverse graph source temporary : Nat}
    {family : Int → StorageRole} {region : StorageRole → Prop}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceListComprehensionRun source temporary family before after) : StoredRegionFrame before after region := by
  intro address role owned member
  obtain ⟨object, typed⟩ := storage.core.live address role owned
  exact ⟨sourceListComprehension_existingFrame run address object typed,
    (maintainedHistory_oldOwners storage (snapshotComprehension_history storage run) address role owned).trans owned.symm⟩

theorem sourceShallowRestore_region {before after : OwnedHeap} {target source : Nat} {role : StorageRole} {region : StorageRole → Prop}
    (owned : before.owners target = some role) (different : ∀ other, region other → other ≠ role)
    (run : SourceShallowDictionaryRestoreRun target source before after) : StoredRegionFrame before after region := by
  cases run with
  | restore clear update => exact storedRegionFrame_trans (restoreClear_region owned different clear) (restoreUpdate_region owned different update)

theorem sourceOptionalLevelRestore_region {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    {source : Value} {region : StorageRole → Prop}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (different : ∀ other, region other → other ≠ .levelDictionary)
    (run : SourceOptionalLevelRestoreRun tree source before after) : StoredRegionFrame before after region := by
  cases run with
  | skipped => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | enabled field restore =>
    exact sourceShallowRestore_region (treeFieldRegistry_readOwner (role := .levelDictionary) storage.core.fields (by decide) field) different restore

theorem sourceCopiedIntervalRestore_region {before after : OwnedHeap} {tree children intervals reverse graph source temporary : Nat}
    {region : StorageRole → Prop} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (different : ∀ other, region other → other ≠ .intervalDictionary)
    (run : SourceCopiedDictionaryRestoreRun intervals source temporary StorageRole.intervalList before after) : StoredRegionFrame before after region := by
  cases run with
  | @restore cleared copied afterHeap clear copy update =>
    obtain ⟨clock⟩ := storage.core.clock
    have owned : before.owners intervals = some .intervalDictionary := by
      have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
      simpa [same] using clock.intervalOwned
    have first := restoreClear_region owned different clear
    have current := maintainedStorage_intervalClear storage clear
    have second := snapshotComprehension_region (region := region) current copy
    have copyOwner := maintainedHistory_oldOwners current (snapshotComprehension_history current copy) intervals _ owned
    have third := restoreUpdate_region copyOwner different update
    exact storedRegionFrame_trans first (storedRegionFrame_trans second third)

theorem snapshotDictionaryLists_region {before after : OwnedHeap} {dictionary : Nat} {role : StorageRole}
    {family : Int → StorageRole} {region : StorageRole → Prop} {data : Int → Option (List Value)} {order : List Int}
    (view : SnapshotDictionaryLists before.heap dictionary data order)
    (owned : before.owners dictionary = some role) (dictionaryRegion : region role)
    (registry : ArrayCellRegistry before dictionary family) (cellsRegion : ∀ key, region (family key))
    (frame : StoredRegionFrame before after region) : SnapshotDictionaryLists after.heap dictionary data order := by
  have dictionaryFrame := frame _ _ owned dictionaryRegion
  apply snapshotDictionaryLists_ofRaw (dictionaryFrame.1.trans view.typed) view.absent
  intro key value read
  obtain ⟨cell, values, reference, typed, actual⟩ := view.cells key value read
  have sourceRead : readSubscript before.heap (.reference dictionary) (.integer key) = some value := by
    simpa [readSubscript, view.typed] using read
  obtain ⟨ownedCell, ownedValues, ownedReference, cellOwner, array⟩ := registry.cells key value sourceRead
  have same : cell = ownedCell := Value.reference.inj (reference.symm.trans ownedReference)
  rw [← same] at cellOwner
  exact ⟨cell, values, reference, (frame _ _ cellOwner (cellsRegion key)).1.trans typed, actual⟩

theorem childRegistry_arrayRegistry {state : OwnedHeap} {children : Nat} (registry : ChildCellRegistry state (.reference children)) :
    ArrayCellRegistry state children StorageRole.childList := by
  obtain ⟨address, entries, order, reference, typed, owned⟩ := registry.dictionary
  have same := Value.reference.inj reference
  subst address
  exact ⟨⟨entries, order, typed⟩, registry.cells⟩

theorem timestampStorage_arrayRegistry {state : OwnedHeap} {intervals reverse : Nat}
    {data : Int → Option (List Value)} {order : List Int}
    (clock : TimestampStorage state.owners state.heap (.reference intervals) (.reference reverse))
    (view : SnapshotDictionaryLists state.heap intervals data order) : ArrayCellRegistry state intervals StorageRole.intervalList := by
  refine ⟨⟨view.entries, order, view.typed⟩, ?_⟩
  intro key value read
  obtain ⟨cell, reference, owned⟩ := clock.cellsOwned key value read
  have entryRead : view.entries key = some value := by simpa [SnapshotDictionaryLists.entries, readSubscript, view.typed] using read
  obtain ⟨address, values, actualReference, typed, dataRead⟩ := view.cells key value entryRead
  have same := Value.reference.inj (reference.symm.trans actualReference)
  subst address
  exact ⟨cell, values, reference, owned, typed⟩

end LNF.Reducible.DfsD3
