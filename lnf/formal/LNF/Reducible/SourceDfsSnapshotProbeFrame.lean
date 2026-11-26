module

import LNF.Reducible.SourceDfsRestoreTargetAliases
public import LNF.Reducible.SourceDfsSnapshotProbeOwners

public section

/-! Protect the logical roles ACTUALLY allocated by snapshot capture. Current
    probe-private roles are excluded by native source receiver provenance.
    Generic maintained array histories alone do not imply this frame. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SnapshotPayloadRegion : StorageRole → Prop
  | .privateStorage token => token ∈ [7, 30, 31, 32, 33, 34]
  | _ => False

@[expose] def SnapshotPayloadFrame (before after : OwnedHeap) : Prop := StoredRegionFrame before after SnapshotPayloadRegion

theorem snapshotPayloadFrame_trans {before middle after : OwnedHeap}
    (first : SnapshotPayloadFrame before middle) (second : SnapshotPayloadFrame middle after) : SnapshotPayloadFrame before after :=
  storedRegionFrame_trans first second

theorem snapshotPayloadFrame_private {before after : OwnedHeap} (frame : PrivateStorageFrame before after) : SnapshotPayloadFrame before after := by
  intro address role owned member
  cases role <;> simp only [SnapshotPayloadRegion] at member
  exact frame _ _ owned

theorem snapshotPayloadFrame_allocate {before after : OwnedHeap} {address : Nat} {role : StorageRole} {object : Object}
    (live : StorageLive before) (run : allocateOwned before address role object = some after) : SnapshotPayloadFrame before after :=
  snapshotPayloadFrame_private (privateStorageFrame_allocation live run)

theorem snapshotPayloadFrame_role {before : OwnedHeap} {after : Heap} {role : StorageRole}
    (frame : RoleHeapFrame before.owners before.heap after role) (excluded : ¬ SnapshotPayloadRegion role) :
    SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  apply storedRegionFrame_ofRole frame
  intro other member same
  subst other
  exact excluded member

theorem snapshotRegistry_payloadFrame {before after : OwnedHeap} {dictionary dictionaryToken cellToken : Nat}
    (registry : ArrayCellRegistry before dictionary (fun _ => .privateStorage cellToken))
    (owned : before.owners dictionary = some (.privateStorage dictionaryToken))
    (dictionarySaved : SnapshotPayloadRegion (.privateStorage dictionaryToken))
    (cellSaved : SnapshotPayloadRegion (.privateStorage cellToken))
    (frame : SnapshotPayloadFrame before after) : ArrayCellRegistry after dictionary (fun _ => .privateStorage cellToken) := by
  obtain ⟨entries, order, typed⟩ := registry.typed
  have dictionaryFrame := frame _ _ owned dictionarySaved
  refine ⟨⟨entries, order, dictionaryFrame.1.trans typed⟩, ?_⟩
  intro key value read
  have original : readSubscript before.heap (.reference dictionary) (.integer key) = some value := by
    simpa only [readSubscript, dictionaryFrame.1] using read
  obtain ⟨cell, values, reference, cellOwned, cellTyped⟩ := registry.cells key value original
  have cellFrame := frame _ _ cellOwned cellSaved
  exact ⟨cell, values, reference, cellFrame.2.trans cellOwned, cellFrame.1.trans cellTyped⟩

theorem snapshotSavedMemory_payloadFrame {before after : OwnedHeap} {snapshot : DfsRestoreInputs}
    (saved : SnapshotSavedMemory before snapshot) (frame : SnapshotPayloadFrame before after) : SnapshotSavedMemory after snapshot := by
  have level : SnapshotLevelOwned after.owners snapshot.level := by
    have original := saved.levelOwned
    cases value : snapshot.level <;> simp [SnapshotLevelOwned, value] at original ⊢
    exact (frame _ _ original (by change _ ∈ [7, 30, 31, 32, 33, 34]; decide)).2.trans original
  exact ⟨(frame _ _ saved.childrenOwned (by change _ ∈ [7, 30, 31, 32, 33, 34]; decide)).2.trans saved.childrenOwned,
    snapshotRegistry_payloadFrame saved.childCells saved.childrenOwned (by change _ ∈ [7, 30, 31, 32, 33, 34]; decide) (by change _ ∈ [7, 30, 31, 32, 33, 34]; decide) frame,
    (frame _ _ saved.parentsOwned (by change _ ∈ [7, 30, 31, 32, 33, 34]; decide)).2.trans saved.parentsOwned,
    (frame _ _ saved.rootsOwned (by change _ ∈ [7, 30, 31, 32, 33, 34]; decide)).2.trans saved.rootsOwned, level,
    (frame _ _ saved.intervalsOwned (by change _ ∈ [7, 30, 31, 32, 33, 34]; decide)).2.trans saved.intervalsOwned,
    snapshotRegistry_payloadFrame saved.intervalCells saved.intervalsOwned (by change _ ∈ [7, 30, 31, 32, 33, 34]; decide) (by change _ ∈ [7, 30, 31, 32, 33, 34]; decide) frame,
    (frame _ _ saved.reverseOwned (by change _ ∈ [7, 30, 31, 32, 33, 34]; decide)).2.trans saved.reverseOwned⟩

theorem snapshotLevelContents_payloadFrame {before after : OwnedHeap} {value : Value}
    {level : Option ((Int → Option Value) × List Int)}
    (contents : SnapshotLevelContents before.heap value level) (owned : SnapshotLevelOwned before.owners value)
    (frame : SnapshotPayloadFrame before after) : SnapshotLevelContents after.heap value level := by
  cases level with
  | none => exact contents
  | some payload =>
    cases payload with
    | mk entries order =>
      obtain ⟨address, reference, typed⟩ := contents
      rw [reference] at owned
      exact ⟨address, reference, (frame _ _ owned (by change _ ∈ [7, 30, 31, 32, 33, 34]; decide)).1.trans typed⟩

theorem snapshotContents_payloadFrame {before after : OwnedHeap} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (saved : SnapshotSavedMemory before snapshot) (contents : DfsSnapshotContents before.heap snapshot data)
    (frame : SnapshotPayloadFrame before after) : DfsSnapshotContents after.heap snapshot data :=
  ⟨snapshotDictionaryLists_region contents.children saved.childrenOwned (by change _ ∈ [7, 30, 31, 32, 33, 34]; decide) saved.childCells (by intro key; change _ ∈ [7, 30, 31, 32, 33, 34]; decide) frame,
    (frame _ _ saved.parentsOwned (by change _ ∈ [7, 30, 31, 32, 33, 34]; decide)).1.trans contents.parents,
    (frame _ _ saved.rootsOwned (by change _ ∈ [7, 30, 31, 32, 33, 34]; decide)).1.trans contents.roots,
    snapshotLevelContents_payloadFrame contents.level saved.levelOwned frame,
    snapshotDictionaryLists_region contents.intervals saved.intervalsOwned (by change _ ∈ [7, 30, 31, 32, 33, 34]; decide) saved.intervalCells (by intro key; change _ ∈ [7, 30, 31, 32, 33, 34]; decide) frame,
    (frame _ _ saved.reverseOwned (by change _ ∈ [7, 30, 31, 32, 33, 34]; decide)).1.trans contents.reverse⟩

theorem sourceDfsRestore_snapshotPayloadFrame {before after : OwnedHeap}
    {tree children intervals reverse graph childTemporary intervalTemporary : Nat} {snapshot : DfsRestoreInputs}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before after) :
    SnapshotPayloadFrame before after := snapshotPayloadFrame_private (sourceDfsRestore_privateFrame storage run)

end LNF.Reducible.DfsD3
