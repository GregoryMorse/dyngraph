module

public import LNF.Reducible.SourceUfCaptureMakeSet
import LNF.Reducible.SourceTreeNodeClockPayloadFrames

public section

/-! Captured private snapshots survive actual default DFS node registration.
    Current receivers/roles derive from maintained storage, including the root
    interval slot. Enabled Tree depth/check callbacks remain outside this run. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem dfsRegistration_dictionaryPrivateFrame {before : OwnedHeap} {after : Heap}
    {dictionary : Nat} {role : StorageRole} {key : Int} {value : Value}
    (owned : before.owners dictionary = some role)
    (different : ∀ token, .privateStorage token ≠ role)
    (run : dictionaryWrite before.heap (.reference dictionary) key value = some after) :
    PrivateStorageFrame before ⟨after, before.owners⟩ := by
  obtain ⟨entries, order, typed⟩ := dictionaryWrite_beforeType run
  exact privateStorageFrame_ofRole (dictionaryWrite_roleFrame typed owned run) different

theorem dfsRegistration_arrayPrivateFrame {before : OwnedHeap} {after : Heap}
    {address index : Nat} {role : StorageRole} {value : Value}
    (owned : before.owners address = some role)
    (different : ∀ token, .privateStorage token ≠ role)
    (run : arraySet before.heap (.reference address) index value = some after) :
    PrivateStorageFrame before ⟨after, before.owners⟩ := by
  have actual := run
  cases typed : before.heap address <;> simp [arraySet, typed] at run
  rename_i object
  cases object <;> try simp at run
  exact privateStorageFrame_ofRole (arraySet_roleFrame typed owned actual) different

theorem dfsRegistration_reversePrivateFrame {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph : Nat} {key : Int} {value : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : dictionaryWrite before.heap (.reference reverse) key value = some after) :
    PrivateStorageFrame before ⟨after, before.owners⟩ := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : reverse = clock.reverseAddress := Value.reference.inj clock.reverseReference
  have owned : before.owners reverse = some .reverseDictionary := by simpa [same] using clock.reverseOwned
  exact dfsRegistration_dictionaryPrivateFrame owned (by intro token; simp) run

theorem sourceAddNodeDfs_privateFrame {before after : OwnedHeap}
    {tree children intervals reverse graph childCell intervalCell : Nat} {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    PrivateStorageFrame before after := by
  cases run with
  | @add nodeAdded intervalled edgeHeap firstReverse secondReverse slotted afterHeap edgeRoot intervalRoot augmentedRoot rhsRoot lhsRoot time oldEnd finalStamp initialCell augmentedCell finalCell treeNode edgeArgument edge intervalRootRead initialLookup initialEnd interval first second augmentedRootRead augmentedLookup augmentedEnd slot rhsRootRead lhsRootRead finalLookup finalEnd last =>
    have nodeFrame : PrivateStorageFrame before nodeAdded := by
      intro address token owned
      exact sourceTreeAddNode_clockPayloadFrame storage treeNode _ _ owned rfl
    have nodeStorage := maintainedHistory_projection storage (sourceTreeAddNode_history storage treeNode)
    have edgeFrame : PrivateStorageFrame nodeAdded ⟨edgeHeap,nodeAdded.owners⟩ := by
      intro address token owned
      exact sourceVirtualTreeAddEdge_clockPayloadFrame nodeStorage edge _ _ owned rfl
    have edgeStorage := sourceTreeAddEdge_maintained nodeStorage edge
    have intervalFrame : PrivateStorageFrame ⟨edgeHeap,nodeAdded.owners⟩ intervalled := by
      obtain ⟨clock⟩ := edgeStorage.core.clock
      have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
      have owned : nodeAdded.owners intervals = some .intervalDictionary := by simpa [same] using clock.intervalOwned
      cases interval with
      | store allocate assign =>
        have current := (allocateOwned_old_frame edgeStorage.core.live owned allocate).2.trans owned
        exact privateStorageFrame_trans (privateStorageFrame_allocation edgeStorage.core.live allocate)
          (dfsRegistration_dictionaryPrivateFrame current (by intro token; simp) assign)
    have intervalStorage := maintainedStorage_intervalStore edgeStorage interval
    have firstFrame := dfsRegistration_reversePrivateFrame intervalStorage first
    have firstStorage := maintainedHistory_projection intervalStorage (sourceReverseWrite_history intervalStorage first)
    have secondFrame := dfsRegistration_reversePrivateFrame firstStorage second
    have secondStorage := maintainedHistory_projection firstStorage (sourceReverseWrite_history firstStorage second)
    have slotFrame : PrivateStorageFrame ⟨secondReverse,intervalled.owners⟩ ⟨slotted,intervalled.owners⟩ := by
      obtain ⟨clock⟩ := secondStorage.core.clock
      obtain ⟨address, reference, owned⟩ := clock.cellsOwned _ _ augmentedLookup
      rw [reference] at slot
      exact dfsRegistration_arrayPrivateFrame owned (by intro token; simp) slot
    have slotStorage := maintainedStorage_array secondStorage (arraySet_mutation slot)
    have lastFrame := dfsRegistration_reversePrivateFrame slotStorage last
    exact privateStorageFrame_trans nodeFrame (privateStorageFrame_trans edgeFrame
      (privateStorageFrame_trans intervalFrame (privateStorageFrame_trans firstFrame
        (privateStorageFrame_trans secondFrame (privateStorageFrame_trans slotFrame lastFrame)))))

theorem sourceAddNodeDfs_savedMemoryFrame {before after : OwnedHeap}
    {tree children intervals reverse graph childCell intervalCell : Nat} {node : Int} {saved : UfInsertionSaved}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (memory : UfInsertionSavedMemory before saved)
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    UfInsertionSavedMemory after saved := by
  have frame := sourceAddNodeDfs_privateFrame storage run
  exact ⟨snapshotSavedMemory_privateFrame memory.dfs frame,
    (frame _ 30 memory.childRowsOwned).2.trans memory.childRowsOwned,
    (frame _ 30 memory.intervalRowsOwned).2.trans memory.intervalRowsOwned⟩

end LNF.Reducible.DfsD3
