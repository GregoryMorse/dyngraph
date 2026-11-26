module

public import LNF.Reducible.SourceDfsRestoreRegions

public section

/-! Data retention for the actual chronological restore targets. The frames
    below are produced from current receiver reads/metadata, not premises
    asserting the desired final heap. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def RestoreChildrenRegion : StorageRole → Prop
  | .childDictionary | .childList _ => True
  | _ => False

@[expose] def RestoreIntervalsRegion : StorageRole → Prop
  | .intervalDictionary | .intervalList _ => True
  | _ => False

@[expose] def SnapshotDepthMode (heap : Heap) (tree : Nat) (level : Option ((Int → Option Value) × List Int)) : Prop :=
  readAttribute heap (.reference tree) "use_depth" = some (.boolean level.isSome)

theorem restoreRegion_exactObject {before after : OwnedHeap} {address : Nat} {role : StorageRole} {object : Object}
    (owned : before.owners address = some role) (typed : before.heap address = some object)
    (frame : StoredRegionFrame before after (fun current => current = role)) : after.heap address = some object :=
  (frame _ _ owned rfl).1.trans typed

theorem sourceCopiedChildRestore_region {before after : OwnedHeap} {tree children intervals reverse graph source temporary : Nat}
    {region : StorageRole → Prop} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (different : ∀ other, region other → other ≠ .childDictionary)
    (run : SourceCopiedDictionaryRestoreRun children source temporary StorageRole.childList before after) : StoredRegionFrame before after region := by
  cases run with
  | restore clear copy update =>
    have owned := childRegistry_dictionaryOwned storage.core.children
    have first := restoreClear_region owned different clear
    have current := maintainedStorage_childClear storage clear
    have second := snapshotComprehension_region (region := region) current copy
    have copied := (sourceListComprehension_maintained current copy).1
    have third := restoreUpdate_region (childRegistry_dictionaryOwned copied.core.children) different update
    exact storedRegionFrame_trans first (storedRegionFrame_trans second third)

theorem restoreChildren_dataFrame {before after : OwnedHeap} {children : Nat} {data : Int → Option (List Value)} {order : List Int}
    (registry : ChildCellRegistry before (.reference children))
    (view : SnapshotDictionaryLists before.heap children data order)
    (frame : StoredRegionFrame before after RestoreChildrenRegion) : SnapshotDictionaryLists after.heap children data order :=
  snapshotDictionaryLists_region view (childRegistry_dictionaryOwned registry) (by trivial)
    (childRegistry_arrayRegistry registry) (by intro key; trivial) frame

theorem restoreIntervals_dataFrame {before after : OwnedHeap} {intervals reverse : Nat}
    {data : Int → Option (List Value)} {order : List Int}
    (clock : TimestampStorage before.owners before.heap (.reference intervals) (.reference reverse))
    (view : SnapshotDictionaryLists before.heap intervals data order)
    (frame : StoredRegionFrame before after RestoreIntervalsRegion) : SnapshotDictionaryLists after.heap intervals data order := by
  have owned : before.owners intervals = some .intervalDictionary := by
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    simpa [same] using clock.intervalOwned
  exact snapshotDictionaryLists_region view owned (by trivial)
    (timestampStorage_arrayRegistry clock view) (by intro key; trivial) frame

theorem snapshotDepthMode_attributeFrame {before after : Heap} {tree : Nat}
    {level : Option ((Int → Option Value) × List Int)}
    (mode : SnapshotDepthMode before tree level) (frame : after tree = before tree) : SnapshotDepthMode after tree level := by
  simpa only [SnapshotDepthMode, readAttribute, frame] using mode

theorem sourceOptionalLevelRestore_data {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    {source : Value} {level : Option ((Int → Option Value) × List Int)}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : SnapshotLevelOwned before.owners source) (contents : SnapshotLevelContents before.heap source level)
    (mode : SnapshotDepthMode before.heap tree level)
    (run : SourceOptionalLevelRestoreRun tree source before after) : SnapshotLevelReads after.heap tree level := by
  obtain ⟨entries, order, treeTyped⟩ := storage.core.fields.attributes
  have frame := sourceOptionalLevelRestore_attributeFrame treeTyped run
  have finalMode := snapshotDepthMode_attributeFrame mode frame
  cases level with
  | none =>
    have noLevel : source = .none := contents
    rw [noLevel] at run
    cases run
    exact finalMode
  | some payload =>
    cases payload with
    | mk values keys =>
      obtain ⟨sourceAddress, reference, sourceTyped⟩ := contents
      rw [reference] at run owned
      cases run with
      | @enabled initial final target savedAddress field restore =>
        have targetOwner := treeFieldRegistry_readOwner (role := .levelDictionary) storage.core.fields (by decide) field
        have separate := snapshotReceiver_separate owned targetOwner (by intro token; simp)
        have data := sourceShallowRestore_data sourceTyped separate restore
        have finalField : readAttribute after.heap (.reference tree) "level" = some (.reference target) := by
          simpa only [readAttribute, frame] using field
        exact ⟨finalMode, target, finalField, data⟩

theorem snapshotLevelReads_region {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    {level : Option ((Int → Option Value) × List Int)}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (reads : SnapshotLevelReads before.heap tree level) (treeFrame : after.heap tree = before.heap tree)
    (frame : StoredRegionFrame before after (fun role => role = .levelDictionary)) : SnapshotLevelReads after.heap tree level := by
  cases level with
  | none => simpa only [SnapshotLevelReads, readAttribute, treeFrame] using reads
  | some payload =>
    cases payload with
    | mk values keys =>
      obtain ⟨flag, address, field, typed⟩ := reads
      have owned := treeFieldRegistry_readOwner (role := .levelDictionary) storage.core.fields (by decide) field
      exact ⟨by simpa only [readAttribute, treeFrame] using flag, address,
        by simpa only [readAttribute, treeFrame] using field, restoreRegion_exactObject owned typed frame⟩

end LNF.Reducible.DfsD3
