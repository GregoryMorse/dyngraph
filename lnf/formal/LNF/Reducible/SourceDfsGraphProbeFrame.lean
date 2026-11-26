module

public import LNF.Reducible.SourceDfsCallerGraphNodes

public section

/-! Graph dictionary/set payloads are distinct from snapshot payloads. Native
    private helper operations must protect these actual graph5/6 roles too.
    Generic maintained history cannot supply that result: it permits graph
    mutations. Every later helper frame comes from its actual source effects. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def GraphPayloadRegion : StorageRole → Prop
  | .privateStorage token => token ∈ [5, 6]
  | _ => False

@[expose] def GraphPayloadFrame (before after : OwnedHeap) : Prop := StoredRegionFrame before after GraphPayloadRegion

theorem graphPayloadFrame_trans {before middle after : OwnedHeap}
    (first : GraphPayloadFrame before middle) (second : GraphPayloadFrame middle after) : GraphPayloadFrame before after :=
  storedRegionFrame_trans first second

theorem graphPayloadFrame_private {before after : OwnedHeap} (frame : PrivateStorageFrame before after) : GraphPayloadFrame before after := by
  intro address role owned member
  cases role <;> simp only [GraphPayloadRegion] at member
  exact frame _ _ owned

theorem graphPayloadFrame_allocate {before after : OwnedHeap} {address : Nat} {role : StorageRole} {object : Object}
    (live : StorageLive before) (run : allocateOwned before address role object = some after) : GraphPayloadFrame before after :=
  graphPayloadFrame_private (privateStorageFrame_allocation live run)

theorem graphPayloadFrame_role {before : OwnedHeap} {after : Heap} {role : StorageRole}
    (frame : RoleHeapFrame before.owners before.heap after role) (excluded : ¬ GraphPayloadRegion role) :
    GraphPayloadFrame before ⟨after, before.owners⟩ := by
  apply storedRegionFrame_ofRole frame
  intro other member same
  subst other
  exact excluded member

theorem graphPayloadFrame_registry {before after : OwnedHeap} {dictionary : Nat}
    (registry : GraphCellRegistry before dictionary) (frame : GraphPayloadFrame before after) : GraphCellRegistry after dictionary := by
  have dictionaryFrame := frame _ _ registry.owned (by simp [GraphPayloadRegion, graphDictionaryRole])
  obtain ⟨entries, order, typed⟩ := registry.typed
  refine ⟨dictionaryFrame.2.trans registry.owned, ⟨entries, order, dictionaryFrame.1.trans typed⟩, ?_⟩
  intro key value read
  have original : readSubscript before.heap (.reference dictionary) (.integer key) = some value := by
    simpa only [readSubscript, dictionaryFrame.1] using read
  obtain ⟨cell, values, reference, owned, setRead⟩ := registry.cells key value original
  have cellFrame := frame _ _ owned (by simp [GraphPayloadRegion, graphSuccessorRole])
  exact ⟨cell, values, reference, cellFrame.2.trans owned, cellFrame.1.trans setRead⟩

theorem graphDictionaryWrite_frame {before : OwnedHeap} {after : Heap} {dictionary : Nat} {role : StorageRole} {key : Int} {value : Value}
    (owned : before.owners dictionary = some role) (excluded : ¬ GraphPayloadRegion role)
    (run : dictionaryWrite before.heap (.reference dictionary) key value = some after) : GraphPayloadFrame before ⟨after, before.owners⟩ := by
  obtain ⟨entries, order, typed⟩ := dictionaryWrite_beforeType run
  exact graphPayloadFrame_role (dictionaryWrite_roleFrame typed owned run) excluded

theorem graphArraySet_frame {before : OwnedHeap} {after : Heap} {address index : Nat} {role : StorageRole} {value : Value}
    (owned : before.owners address = some role) (excluded : ¬ GraphPayloadRegion role)
    (run : arraySet before.heap (.reference address) index value = some after) : GraphPayloadFrame before ⟨after, before.owners⟩ := by
  have actual := run
  cases typed : before.heap address <;> simp [arraySet, typed] at run
  rename_i object
  cases object <;> try simp at run
  exact graphPayloadFrame_role (arraySet_roleFrame typed owned actual) excluded

theorem graphOwnedArrayStore_frame {before after : OwnedHeap} {dictionary address : Nat} {role cellRole : StorageRole} {key : Int} {values : List Value}
    (live : StorageLive before) (owned : before.owners dictionary = some role) (excluded : ¬ GraphPayloadRegion role)
    (run : OwnedArrayStoreRun before (.reference dictionary) key address cellRole values after) : GraphPayloadFrame before after := by
  cases run with
  | store allocate assign =>
    have first := graphPayloadFrame_allocate live allocate
    have current := (allocateOwned_old_frame live owned allocate).2.trans owned
    exact graphPayloadFrame_trans first (graphDictionaryWrite_frame current excluded assign)

theorem sourceReverseWrite_graphFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {key : Int} {value : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : dictionaryWrite before.heap (.reference reverse) key value = some after) : GraphPayloadFrame before ⟨after, before.owners⟩ := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : reverse = clock.reverseAddress := Value.reference.inj clock.reverseReference
  have owned : before.owners reverse = some .reverseDictionary := by simpa [same] using clock.reverseOwned
  exact graphDictionaryWrite_frame owned (by simp [GraphPayloadRegion]) run

theorem sourceDfsSnapshot_graphFrame {before after : OwnedHeap} {tree children intervals reverse graph tuple : Nat} {snapshot : DfsRestoreInputs}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDfsSnapshotRun tree children intervals reverse before snapshot tuple after) : GraphPayloadFrame before after := by
  have frame := sourceDfsSnapshot_ownedFrame storage run
  exact fun address role owned member => frame address role owned trivial

theorem sourceDfsRestore_graphFrame {before after : OwnedHeap} {tree children intervals reverse graph childTemporary intervalTemporary : Nat}
    {snapshot : DfsRestoreInputs} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before after) : GraphPayloadFrame before after :=
  graphPayloadFrame_private (sourceDfsRestore_privateFrame storage run)

end LNF.Reducible.DfsD3
