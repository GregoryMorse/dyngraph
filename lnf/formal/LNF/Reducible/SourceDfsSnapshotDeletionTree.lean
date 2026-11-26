module

public import LNF.Reducible.SourceDfsSnapshotNodePayload

public section

/-! Actual deletion Tree/ordered-selector writes protect saved payloads.
    The ordinary BEFORE succ pointer binds the Tree field to its constructed
    all-key child registry; no arbitrary future receiver certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem snapshotArrayRemove_frame {before : OwnedHeap} {after : Heap} {address : Nat} {role : StorageRole} {value : Value}
    (owned : before.owners address = some role) (excluded : ¬ SnapshotPayloadRegion role)
    (run : arrayRemove before.heap (.reference address) value = some after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  cases typed : before.heap address <;> simp [arrayRemove, typed] at run
  rename_i object
  cases object <;> try simp at run
  obtain ⟨present, equal⟩ := run
  rw [← equal]
  exact snapshotPayloadFrame_role (replaceOwned_roleFrame _ owned) excluded

theorem snapshotOrderedInsert_frame {before : OwnedHeap} {after : Heap} {address : Nat} {role : StorageRole}
    {method : OrderedTreeInsertion} {target : Int}
    (owned : before.owners address = some role) (excluded : ¬ SnapshotPayloadRegion role)
    (run : orderedTreeInsert before.heap (.reference address) method target = some after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  have insert : ∃ index, arrayInsertAt before.heap (.reference address) index (.integer target) = some after := by
    cases method with
    | first => exact ⟨0, run⟩
    | after previous =>
      cases index : arrayFirstIndex before.heap (.reference address) (.integer previous) <;> simp [orderedTreeInsert, index] at run
      exact ⟨_, run⟩
  obtain ⟨index, actual⟩ := insert
  cases typed : before.heap address <;> simp [arrayInsertAt, typed] at actual
  rename_i object
  cases object <;> try simp at actual
  rw [← actual]
  exact snapshotPayloadFrame_role (replaceOwned_roleFrame _ owned) excluded

theorem treeRemoveCore_snapshotFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {source target root : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : TreeRemoveCoreRun before.heap (.reference tree) source target root after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  cases run with
  | virtualSkip => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | virtualErase header virtual rootRead present erase =>
    obtain ⟨address, reference, owned⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
    rw [reference] at erase
    exact snapshotArrayRemove_frame owned (by simp [SnapshotPayloadRegion]) erase
  | @real rootChildren dictionary h1 h2 finalHeap header nonVirtual rootRead append erase parentRead assign =>
    have same := Option.some.inj (header.successorRead.symm.trans succField)
    have childRead := header.childrenRead
    rw [same] at rootRead childRead
    obtain ⟨rootAddress, rootValues, rootReference, rootOwner, rootTyped⟩ := storage.core.children.cells root _ rootRead
    obtain ⟨childAddress, childValues, childReference, childOwner, childTyped⟩ := storage.core.children.cells source _ childRead
    rw [rootReference] at append
    rw [childReference] at erase
    have first := snapshotArrayAppend_frame rootOwner (by simp [SnapshotPayloadRegion]) append
    have second := snapshotArrayRemove_frame (before := ⟨h1, before.owners⟩) childOwner (by simp [SnapshotPayloadRegion]) erase
    have current := maintainedStorage_array (maintainedStorage_array storage (arrayAppend_mutation _ _ _ _ append)) (arrayRemove_mutation _ _ _ _ erase)
    obtain ⟨parentAddress, parentReference, parentOwner⟩ := current.core.fields.fields "pred" .parentDictionary (by decide) _ parentRead
    rw [parentReference] at assign
    have third := snapshotDictionaryWrite_frame parentOwner (by simp [SnapshotPayloadRegion]) assign
    exact snapshotPayloadFrame_trans first (snapshotPayloadFrame_trans second third)

theorem treeAddCore_snapshotFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {source target root : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : TreeAddCoreRun before.heap (.reference tree) source target root after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  cases run with
  | virtualAppend header virtual rootRead append =>
    obtain ⟨address, reference, owned⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
    rw [reference] at append
    exact snapshotArrayAppend_frame owned (by simp [SnapshotPayloadRegion]) append
  | real header nonVirtual successorRead rootRead erase childrenRead append parentRead assign =>
    have same := Option.some.inj (successorRead.symm.trans succField)
    rw [same] at rootRead childrenRead
    obtain ⟨rootAddress, rootValues, rootReference, rootOwner, rootTyped⟩ := storage.core.children.cells root _ rootRead
    rw [rootReference] at erase
    have first := snapshotArrayRemove_frame rootOwner (by simp [SnapshotPayloadRegion]) erase
    have removed := maintainedStorage_array storage (arrayRemove_mutation _ _ _ _ erase)
    obtain ⟨childAddress, childValues, childReference, childOwner, childTyped⟩ := removed.core.children.cells source _ childrenRead
    rw [childReference] at append
    have second := snapshotArrayAppend_frame childOwner (by simp [SnapshotPayloadRegion]) append
    have current := maintainedStorage_array removed (arrayAppend_mutation _ _ _ _ append)
    obtain ⟨parentAddress, parentReference, parentOwner⟩ := current.core.fields.fields "pred" .parentDictionary (by decide) _ parentRead
    rw [parentReference] at assign
    have third := snapshotDictionaryWrite_frame parentOwner (by simp [SnapshotPayloadRegion]) assign
    exact snapshotPayloadFrame_trans first (snapshotPayloadFrame_trans second third)

theorem sourceTreeRemoveEdge_snapshotFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {source target root : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceDefaultTreeRemoveEdgeRun before.heap tree source target root after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  cases run with
  | returned body depthFalse checkFalse => exact treeRemoveCore_snapshotFrame storage succField body

theorem sourceTreeAddEdge_snapshotFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {source target root : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceDefaultTreeAddEdgeRun before.heap tree source target root after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  cases run with
  | virtualReturn header virtual rootRead append => exact treeAddCore_snapshotFrame storage succField (.virtualAppend header virtual rootRead append)
  | realReturn different body depthFalse checkFalse => exact treeAddCore_snapshotFrame storage succField body

theorem sourcePrimitiveHistory_succField {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : MaintainedBackendHistory tree children intervals reverse graph before after) :
    readAttribute after.heap (.reference tree) "succ" = some (.reference children) := by
  obtain ⟨entries, order, typed⟩ := storage.core.fields.attributes
  simpa only [readAttribute, maintainedHistory_attributeFrame typed run] using succField

theorem sourceOrderedTreeAdd_snapshotFrame {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph : Nat} {source target root : Int} {method : OrderedTreeInsertion}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceDefaultOrderedTreeAddRun method before.heap tree source target root after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  cases run with
  | virtualReturn header virtual rootField firstInsert firstSuccessors firstChildren erase secondSuccessors secondChildren secondInsert =>
    obtain ⟨rootAddress, rootReference, rootOwner⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootField
    rw [rootReference] at firstInsert
    have f1 := snapshotOrderedInsert_frame rootOwner (by simp [SnapshotPayloadRegion]) firstInsert
    have s1 := maintainedStorage_array storage (orderedTreeInsert_mutation firstInsert)
    have field1 := sourcePrimitiveHistory_succField storage succField (.array (orderedTreeInsert_mutation firstInsert) (.done _))
    have same1 := Option.some.inj (firstSuccessors.symm.trans field1)
    rw [same1] at firstChildren
    obtain ⟨address1, values1, reference1, owned1, typed1⟩ := s1.core.children.cells source _ firstChildren
    rw [reference1] at erase
    have f2 := snapshotArrayRemove_frame owned1 (by simp [SnapshotPayloadRegion]) erase
    have s2 := maintainedStorage_array s1 (arrayRemove_mutation _ _ _ _ erase)
    have field2 := sourcePrimitiveHistory_succField s1 field1 (.array (arrayRemove_mutation _ _ _ _ erase) (.done _))
    have same2 := Option.some.inj (secondSuccessors.symm.trans field2)
    rw [same2] at secondChildren
    obtain ⟨address2, values2, reference2, owned2, typed2⟩ := s2.core.children.cells source _ secondChildren
    rw [reference2] at secondInsert
    have f3 := snapshotOrderedInsert_frame owned2 (by simp [SnapshotPayloadRegion]) secondInsert
    exact snapshotPayloadFrame_trans f1 (snapshotPayloadFrame_trans f2 f3)
  | realReturn header nonVirtual firstSuccessors rootRead rootLookup erase secondSuccessors sourceLookup insert parentField parentWrite depthFalse checkFalse =>
    have same1 := Option.some.inj (firstSuccessors.symm.trans succField)
    rw [same1] at rootLookup
    obtain ⟨rootAddress, rootValues, rootReference, rootOwner, rootTyped⟩ := storage.core.children.cells root _ rootLookup
    rw [rootReference] at erase
    have f1 := snapshotArrayRemove_frame rootOwner (by simp [SnapshotPayloadRegion]) erase
    have s1 := maintainedStorage_array storage (arrayRemove_mutation _ _ _ _ erase)
    have field1 := sourcePrimitiveHistory_succField storage succField (.array (arrayRemove_mutation _ _ _ _ erase) (.done _))
    have same2 := Option.some.inj (secondSuccessors.symm.trans field1)
    rw [same2] at sourceLookup
    obtain ⟨address, values, reference, owned, typed⟩ := s1.core.children.cells source _ sourceLookup
    rw [reference] at insert
    have f2 := snapshotOrderedInsert_frame owned (by simp [SnapshotPayloadRegion]) insert
    have s2 := maintainedStorage_array s1 (orderedTreeInsert_mutation insert)
    obtain ⟨parentAddress, parentReference, parentOwner⟩ := s2.core.fields.fields "pred" .parentDictionary (by decide) _ parentField
    rw [parentReference] at parentWrite
    have f3 := snapshotDictionaryWrite_frame parentOwner (by simp [SnapshotPayloadRegion]) parentWrite
    exact snapshotPayloadFrame_trans f1 (snapshotPayloadFrame_trans f2 f3)

theorem sourceLocateNextTrigger_snapshotFrame {before after : OwnedHeap}
    {tree children intervals reverse graph pred vc : Nat} {source target nextTrigger nextRoot : Int} {trigger previousRoot : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceLocateNextTriggerRun tree children intervals reverse pred vc source target trigger previousRoot before nextTrigger nextRoot after) : SnapshotPayloadFrame before after := by
  cases run with
  | locate cacheAllocate selection reverseRead parentField parentRead remove add lca =>
    have f1 := snapshotPayloadFrame_allocate storage.core.live cacheAllocate
    have s1 := maintainedStorage_allocate storage cacheAllocate
    have field1 := sourcePrimitiveHistory_succField storage succField (.allocate cacheAllocate (.done _))
    have f2 := sourceTreeRemoveEdge_snapshotFrame s1 field1 remove
    have removes := sourceTreeRemoveEdge_history s1 remove
    have s2 := maintainedHistory_projection s1 removes
    have field2 := sourcePrimitiveHistory_succField s1 field1 removes
    have f3 := sourceOrderedTreeAdd_snapshotFrame s2 field2 add
    exact snapshotPayloadFrame_trans f1 (snapshotPayloadFrame_trans f2 f3)

end LNF.Reducible.DfsD3
