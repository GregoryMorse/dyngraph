module

public import LNF.Reducible.SourceDfsCallerOptionalRollback
import LNF.Reducible.SourceCallerOuterEnvironment

public section

/-! Protect the actual whole-rebuild return tuple (private role14).
The existing graph-frame source inductions are specialized to this disjoint
role, reusing receiver ownership, maintained projections and cursor lemmas.
Frozen graph5/6 and snapshot7/30--34 frames are preserved unchanged. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def RebuildReturnRegion : StorageRole → Prop
  | .privateStorage token => token ∈ [14]
  | _ => False

@[expose] def RebuildReturnFrame (before after : OwnedHeap) : Prop := StoredRegionFrame before after RebuildReturnRegion

private theorem returnTuple_graphPayloadFrame_trans {before middle after : OwnedHeap}
    (first : RebuildReturnFrame before middle) (second : RebuildReturnFrame middle after) : RebuildReturnFrame before after :=
  storedRegionFrame_trans first second

private theorem returnTuple_graphPayloadFrame_private {before after : OwnedHeap} (frame : PrivateStorageFrame before after) : RebuildReturnFrame before after := by
  intro address role owned member
  cases role <;> simp only [RebuildReturnRegion] at member
  exact frame _ _ owned

private theorem returnTuple_graphPayloadFrame_allocate {before after : OwnedHeap} {address : Nat} {role : StorageRole} {object : Object}
    (live : StorageLive before) (run : allocateOwned before address role object = some after) : RebuildReturnFrame before after :=
  returnTuple_graphPayloadFrame_private (privateStorageFrame_allocation live run)

private theorem returnTuple_graphPayloadFrame_role {before : OwnedHeap} {after : Heap} {role : StorageRole}
    (frame : RoleHeapFrame before.owners before.heap after role) (excluded : ¬ RebuildReturnRegion role) :
    RebuildReturnFrame before ⟨after, before.owners⟩ := by
  apply storedRegionFrame_ofRole frame
  intro other member same
  subst other
  exact excluded member

private theorem returnTuple_graphDictionaryWrite_frame {before : OwnedHeap} {after : Heap} {dictionary : Nat} {role : StorageRole} {key : Int} {value : Value}
    (owned : before.owners dictionary = some role) (excluded : ¬ RebuildReturnRegion role)
    (run : dictionaryWrite before.heap (.reference dictionary) key value = some after) : RebuildReturnFrame before ⟨after, before.owners⟩ := by
  obtain ⟨entries, order, typed⟩ := dictionaryWrite_beforeType run
  exact returnTuple_graphPayloadFrame_role (dictionaryWrite_roleFrame typed owned run) excluded

private theorem returnTuple_graphArraySet_frame {before : OwnedHeap} {after : Heap} {address index : Nat} {role : StorageRole} {value : Value}
    (owned : before.owners address = some role) (excluded : ¬ RebuildReturnRegion role)
    (run : arraySet before.heap (.reference address) index value = some after) : RebuildReturnFrame before ⟨after, before.owners⟩ := by
  have actual := run
  cases typed : before.heap address <;> simp [arraySet, typed] at run
  rename_i object
  cases object <;> try simp at run
  exact returnTuple_graphPayloadFrame_role (arraySet_roleFrame typed owned actual) excluded

private theorem returnTuple_sourceReverseWrite_graphFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {key : Int} {value : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : dictionaryWrite before.heap (.reference reverse) key value = some after) : RebuildReturnFrame before ⟨after, before.owners⟩ := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : reverse = clock.reverseAddress := Value.reference.inj clock.reverseReference
  have owned : before.owners reverse = some .reverseDictionary := by simpa [same] using clock.reverseOwned
  exact returnTuple_graphDictionaryWrite_frame owned (by simp [RebuildReturnRegion]) run

private theorem returnTuple_graphArrayAppend_frame {before : OwnedHeap} {after : Heap} {address : Nat} {role : StorageRole} {value : Value}
    (owned : before.owners address = some role) (excluded : ¬ RebuildReturnRegion role)
    (run : arrayAppend before.heap (.reference address) value = some after) : RebuildReturnFrame before ⟨after, before.owners⟩ := by
  have actual := run
  cases typed : before.heap address <;> simp [arrayAppend, typed] at run
  rename_i object
  cases object <;> try simp at run
  exact returnTuple_graphPayloadFrame_role (arrayAppend_roleFrame typed owned actual) excluded

private theorem returnTuple_graphArrayPop_frame {before : OwnedHeap} {after : Heap} {address : Nat} {role : StorageRole} {value : Value}
    (owned : before.owners address = some role) (excluded : ¬ RebuildReturnRegion role)
    (run : arrayPopLast before.heap (.reference address) = some (value, after)) : RebuildReturnFrame before ⟨after, before.owners⟩ := by
  cases typed : before.heap address <;> simp [arrayPopLast, typed] at run
  rename_i object
  cases object <;> try simp at run
  rename_i values
  cases reversed : values.reverse <;> simp [reversed] at run
  obtain ⟨rfl, rfl⟩ := run
  exact returnTuple_graphPayloadFrame_role (replaceOwned_roleFrame _ owned) excluded

private theorem returnTuple_graphStringWrite_frame {before : OwnedHeap} {after : Heap} {address : Nat} {key : String} {value : Value}
    (owned : before.owners address = some privateFrameRole)
    (run : stringKeyWrite before.heap (.reference address) key value = some after) : RebuildReturnFrame before ⟨after, before.owners⟩ := by
  obtain ⟨entries, order, typed⟩ := stringKeyWrite_beforeType run
  exact returnTuple_graphPayloadFrame_role (stringKeyWrite_roleFrame typed owned run) (by simp [RebuildReturnRegion, privateFrameRole])

private theorem returnTuple_graphArrayRemove_frame {before : OwnedHeap} {after : Heap} {address : Nat} {role : StorageRole} {value : Value}
    (owned : before.owners address = some role) (excluded : ¬ RebuildReturnRegion role)
    (run : arrayRemove before.heap (.reference address) value = some after) : RebuildReturnFrame before ⟨after, before.owners⟩ := by
  cases typed : before.heap address <;> simp [arrayRemove, typed] at run
  rename_i object
  cases object <;> try simp at run
  obtain ⟨present, equal⟩ := run
  rw [← equal]
  exact returnTuple_graphPayloadFrame_role (replaceOwned_roleFrame _ owned) excluded

private theorem returnTuple_graphOrderedInsert_frame {before : OwnedHeap} {after : Heap} {address : Nat} {role : StorageRole}
    {method : OrderedTreeInsertion} {target : Int}
    (owned : before.owners address = some role) (excluded : ¬ RebuildReturnRegion role)
    (run : orderedTreeInsert before.heap (.reference address) method target = some after) : RebuildReturnFrame before ⟨after, before.owners⟩ := by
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
  exact returnTuple_graphPayloadFrame_role (replaceOwned_roleFrame _ owned) excluded

private theorem returnTuple_treeRemoveCore_graphFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {source target root : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : TreeRemoveCoreRun before.heap (.reference tree) source target root after) : RebuildReturnFrame before ⟨after, before.owners⟩ := by
  cases run with
  | virtualSkip => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | virtualErase header virtual rootRead present erase =>
    obtain ⟨address, reference, owned⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
    rw [reference] at erase
    exact returnTuple_graphArrayRemove_frame owned (by simp [RebuildReturnRegion]) erase
  | @real rootChildren dictionary h1 h2 finalHeap header nonVirtual rootRead append erase parentRead assign =>
    have same := Option.some.inj (header.successorRead.symm.trans succField)
    have childRead := header.childrenRead
    rw [same] at rootRead childRead
    obtain ⟨rootAddress, rootValues, rootReference, rootOwner, rootTyped⟩ := storage.core.children.cells root _ rootRead
    obtain ⟨childAddress, childValues, childReference, childOwner, childTyped⟩ := storage.core.children.cells source _ childRead
    rw [rootReference] at append
    rw [childReference] at erase
    have first := returnTuple_graphArrayAppend_frame rootOwner (by simp [RebuildReturnRegion]) append
    have second := returnTuple_graphArrayRemove_frame (before := ⟨h1, before.owners⟩) childOwner (by simp [RebuildReturnRegion]) erase
    have current := maintainedStorage_array (maintainedStorage_array storage (arrayAppend_mutation _ _ _ _ append)) (arrayRemove_mutation _ _ _ _ erase)
    obtain ⟨parentAddress, parentReference, parentOwner⟩ := current.core.fields.fields "pred" .parentDictionary (by decide) _ parentRead
    rw [parentReference] at assign
    have third := returnTuple_graphDictionaryWrite_frame parentOwner (by simp [RebuildReturnRegion]) assign
    exact returnTuple_graphPayloadFrame_trans first (returnTuple_graphPayloadFrame_trans second third)

private theorem returnTuple_treeAddCore_graphFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {source target root : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : TreeAddCoreRun before.heap (.reference tree) source target root after) : RebuildReturnFrame before ⟨after, before.owners⟩ := by
  cases run with
  | virtualAppend header virtual rootRead append =>
    obtain ⟨address, reference, owned⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
    rw [reference] at append
    exact returnTuple_graphArrayAppend_frame owned (by simp [RebuildReturnRegion]) append
  | real header nonVirtual successorRead rootRead erase childrenRead append parentRead assign =>
    have same := Option.some.inj (successorRead.symm.trans succField)
    rw [same] at rootRead childrenRead
    obtain ⟨rootAddress, rootValues, rootReference, rootOwner, rootTyped⟩ := storage.core.children.cells root _ rootRead
    rw [rootReference] at erase
    have first := returnTuple_graphArrayRemove_frame rootOwner (by simp [RebuildReturnRegion]) erase
    have removed := maintainedStorage_array storage (arrayRemove_mutation _ _ _ _ erase)
    obtain ⟨childAddress, childValues, childReference, childOwner, childTyped⟩ := removed.core.children.cells source _ childrenRead
    rw [childReference] at append
    have second := returnTuple_graphArrayAppend_frame childOwner (by simp [RebuildReturnRegion]) append
    have current := maintainedStorage_array removed (arrayAppend_mutation _ _ _ _ append)
    obtain ⟨parentAddress, parentReference, parentOwner⟩ := current.core.fields.fields "pred" .parentDictionary (by decide) _ parentRead
    rw [parentReference] at assign
    have third := returnTuple_graphDictionaryWrite_frame parentOwner (by simp [RebuildReturnRegion]) assign
    exact returnTuple_graphPayloadFrame_trans first (returnTuple_graphPayloadFrame_trans second third)

private theorem returnTuple_sourceTreeRemoveEdge_graphFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {source target root : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceDefaultTreeRemoveEdgeRun before.heap tree source target root after) : RebuildReturnFrame before ⟨after, before.owners⟩ := by
  cases run with
  | returned body depthFalse checkFalse => exact returnTuple_treeRemoveCore_graphFrame storage succField body

private theorem returnTuple_sourceTreeAddEdge_graphFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {source target root : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceDefaultTreeAddEdgeRun before.heap tree source target root after) : RebuildReturnFrame before ⟨after, before.owners⟩ := by
  cases run with
  | virtualReturn header virtual rootRead append => exact returnTuple_treeAddCore_graphFrame storage succField (.virtualAppend header virtual rootRead append)
  | realReturn different body depthFalse checkFalse => exact returnTuple_treeAddCore_graphFrame storage succField body

private theorem returnTuple_sourceOrderedTreeAdd_graphFrame {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph : Nat} {source target root : Int} {method : OrderedTreeInsertion}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceDefaultOrderedTreeAddRun method before.heap tree source target root after) : RebuildReturnFrame before ⟨after, before.owners⟩ := by
  cases run with
  | virtualReturn header virtual rootField firstInsert firstSuccessors firstChildren erase secondSuccessors secondChildren secondInsert =>
    obtain ⟨rootAddress, rootReference, rootOwner⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootField
    rw [rootReference] at firstInsert
    have f1 := returnTuple_graphOrderedInsert_frame rootOwner (by simp [RebuildReturnRegion]) firstInsert
    have s1 := maintainedStorage_array storage (orderedTreeInsert_mutation firstInsert)
    have field1 := sourcePrimitiveHistory_succField storage succField (.array (orderedTreeInsert_mutation firstInsert) (.done _))
    have same1 := Option.some.inj (firstSuccessors.symm.trans field1)
    rw [same1] at firstChildren
    obtain ⟨address1, values1, reference1, owned1, typed1⟩ := s1.core.children.cells source _ firstChildren
    rw [reference1] at erase
    have f2 := returnTuple_graphArrayRemove_frame owned1 (by simp [RebuildReturnRegion]) erase
    have s2 := maintainedStorage_array s1 (arrayRemove_mutation _ _ _ _ erase)
    have field2 := sourcePrimitiveHistory_succField s1 field1 (.array (arrayRemove_mutation _ _ _ _ erase) (.done _))
    have same2 := Option.some.inj (secondSuccessors.symm.trans field2)
    rw [same2] at secondChildren
    obtain ⟨address2, values2, reference2, owned2, typed2⟩ := s2.core.children.cells source _ secondChildren
    rw [reference2] at secondInsert
    have f3 := returnTuple_graphOrderedInsert_frame owned2 (by simp [RebuildReturnRegion]) secondInsert
    exact returnTuple_graphPayloadFrame_trans f1 (returnTuple_graphPayloadFrame_trans f2 f3)
  | realReturn header nonVirtual firstSuccessors rootRead rootLookup erase secondSuccessors sourceLookup insert parentField parentWrite depthFalse checkFalse =>
    have same1 := Option.some.inj (firstSuccessors.symm.trans succField)
    rw [same1] at rootLookup
    obtain ⟨rootAddress, rootValues, rootReference, rootOwner, rootTyped⟩ := storage.core.children.cells root _ rootLookup
    rw [rootReference] at erase
    have f1 := returnTuple_graphArrayRemove_frame rootOwner (by simp [RebuildReturnRegion]) erase
    have s1 := maintainedStorage_array storage (arrayRemove_mutation _ _ _ _ erase)
    have field1 := sourcePrimitiveHistory_succField storage succField (.array (arrayRemove_mutation _ _ _ _ erase) (.done _))
    have same2 := Option.some.inj (secondSuccessors.symm.trans field1)
    rw [same2] at sourceLookup
    obtain ⟨address, values, reference, owned, typed⟩ := s1.core.children.cells source _ sourceLookup
    rw [reference] at insert
    have f2 := returnTuple_graphOrderedInsert_frame owned (by simp [RebuildReturnRegion]) insert
    have s2 := maintainedStorage_array s1 (orderedTreeInsert_mutation insert)
    obtain ⟨parentAddress, parentReference, parentOwner⟩ := s2.core.fields.fields "pred" .parentDictionary (by decide) _ parentField
    rw [parentReference] at parentWrite
    have f3 := returnTuple_graphDictionaryWrite_frame parentOwner (by simp [RebuildReturnRegion]) parentWrite
    exact returnTuple_graphPayloadFrame_trans f1 (returnTuple_graphPayloadFrame_trans f2 f3)

private theorem returnTuple_sourceLocateNextTrigger_graphFrame {before after : OwnedHeap}
    {tree children intervals reverse graph pred vc : Nat} {source target nextTrigger nextRoot : Int} {trigger previousRoot : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceLocateNextTriggerRun tree children intervals reverse pred vc source target trigger previousRoot before nextTrigger nextRoot after) : RebuildReturnFrame before after := by
  cases run with
  | locate cacheAllocate selection reverseRead parentField parentRead remove add lca =>
    have f1 := returnTuple_graphPayloadFrame_allocate storage.core.live cacheAllocate
    have s1 := maintainedStorage_allocate storage cacheAllocate
    have field1 := sourcePrimitiveHistory_succField storage succField (.allocate cacheAllocate (.done _))
    have f2 := returnTuple_sourceTreeRemoveEdge_graphFrame s1 field1 remove
    have removes := sourceTreeRemoveEdge_history s1 remove
    have s2 := maintainedHistory_projection s1 removes
    have field2 := sourcePrimitiveHistory_succField s1 field1 removes
    have f3 := returnTuple_sourceOrderedTreeAdd_graphFrame s2 field2 add
    exact returnTuple_graphPayloadFrame_trans f1 (returnTuple_graphPayloadFrame_trans f2 f3)

end LNF.Reducible.DfsD3

set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem returnTuple_graphVisitedInsert_frame {before : OwnedHeap} {after : Heap} {visited : Nat} {node : Int}
    (owned : before.owners visited = some privateVisitedRole)
    (run : visitedInsert before.heap (.reference visited) (.integer node) = some after) : RebuildReturnFrame before ⟨after, before.owners⟩ := by
  have actual := run
  cases typed : before.heap visited <;> simp [visitedInsert, typed] at run
  rename_i object
  cases object <;> try simp at run
  exact returnTuple_graphPayloadFrame_role (visitedInsert_roleFrame typed owned actual) (by simp [RebuildReturnRegion, privateVisitedRole])

private theorem returnTuple_graphNativeSet_frame {before : OwnedHeap} {after : Heap} {address : Nat} {role : StorageRole} {method : NativeGraphSetMethod} {node : Int}
    (owned : before.owners address = some role) (excluded : ¬ RebuildReturnRegion role)
    (run : SourceNativeGraphSetRun method before.heap (.reference address) node after) : RebuildReturnFrame before ⟨after, before.owners⟩ := by
  cases run with
  | addPresent => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | discardAbsent => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | addFresh => exact returnTuple_graphPayloadFrame_role (replaceOwned_roleFrame _ owned) excluded
  | removePresent => exact returnTuple_graphPayloadFrame_role (replaceOwned_roleFrame _ owned) excluded
  | discardPresent => exact returnTuple_graphPayloadFrame_role (replaceOwned_roleFrame _ owned) excluded

private theorem returnTuple_timestampRun_graphFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph index : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : TimestampHeapRun (.reference intervals) (.reference reverse) node index time before.heap after) : RebuildReturnFrame before ⟨after, before.owners⟩ := by
  obtain ⟨clock⟩ := storage.core.clock
  cases run with
  | @write middle finalHeap cell lookup slot reverseWrite =>
    obtain ⟨address, reference, owned⟩ := clock.cellsOwned node cell lookup
    rw [reference] at slot
    have first := returnTuple_graphArraySet_frame owned (by simp [RebuildReturnRegion]) slot
    have current := maintainedStorage_array storage (arraySet_mutation slot)
    exact returnTuple_graphPayloadFrame_trans first (returnTuple_sourceReverseWrite_graphFrame current reverseWrite)

private theorem returnTuple_optionalTimestamp_graphFrame {before after : OwnedHeap} {tree children intervals reverse graph index : Nat}
    {node time : Int} {enabled : Prop} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : OptionalTimestampRun (.reference intervals) (.reference reverse) node index time enabled before after) : RebuildReturnFrame before after := by
  cases run with
  | skip => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | write enabled actual => exact returnTuple_timestampRun_graphFrame storage actual

private theorem returnTuple_sourceDeletionEnterClock_graphFrame {before after : OwnedHeap} {tree children intervals reverse graph ci vc visited : Nat}
    {node time nextTime : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners visited = some privateVisitedRole)
    (run : SourceDeletionEnterClockRun intervals reverse ci vc visited node time before nextTime after) : RebuildReturnFrame before after := by
  cases run with
  | enter visit guardRead clock =>
    have first := returnTuple_graphVisitedInsert_frame owned visit
    have visits := rebuildVisitedInsert_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) visit
    exact returnTuple_graphPayloadFrame_trans first (returnTuple_optionalTimestamp_graphFrame (maintainedHistory_projection storage visits) clock)

private theorem returnTuple_sourceDeletionExitClock_graphFrame {before after : OwnedHeap} {tree children intervals reverse graph ci : Nat}
    {node time nextTime : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners ci = some privateWindowRole)
    (run : SourceDeletionExitClockRun intervals reverse ci node time before nextTime after) : RebuildReturnFrame before after := by
  cases run with
  | skip => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | @write timestamped finalHeap guardRead clock lowWrite =>
    have first := returnTuple_timestampRun_graphFrame storage clock
    have second := returnTuple_graphArraySet_frame (before := ⟨timestamped, before.owners⟩) owned (by simp [RebuildReturnRegion, privateWindowRole]) lowWrite
    exact returnTuple_graphPayloadFrame_trans first second

private theorem returnTuple_sourceDeletionClear_graphFrame {heap after : Heap} {owners : StorageOwners} {tree children intervals reverse graph array index : Nat} {node root : Int}
    (storage : MaintainedBackendStorage ⟨heap, owners⟩ tree children intervals reverse graph)
    (succField : readAttribute heap (.reference tree) "succ" = some (.reference children))
    (run : SourceDeletionClearRun tree node root array index heap after) : RebuildReturnFrame ⟨heap, owners⟩ ⟨after, owners⟩ := by
  induction run with
  | done => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | step read remove tail ih =>
    have first := returnTuple_sourceTreeRemoveEdge_graphFrame storage succField remove
    have history := sourceTreeRemoveEdge_history storage remove
    exact returnTuple_graphPayloadFrame_trans first (ih (maintainedHistory_projection storage history) (sourcePrimitiveHistory_succField storage succField history))

private theorem returnTuple_sourceDeletionIteratorCreate_graphFrame {before after : OwnedHeap} {tree graph reverse vc : Nat} {node : Int} {candidates : Bool} {cursor : Value}
    (live : StorageLive before)
    (run : SourceDeletionIteratorCreateRun candidates tree graph reverse vc node before cursor after) : RebuildReturnFrame before after := by
  cases run with
  | native source typed allocate => exact returnTuple_graphPayloadFrame_allocate live allocate
  | reverseKeys source typed allocate => exact returnTuple_graphPayloadFrame_allocate live allocate

private theorem returnTuple_sourceDeletionNext_graphFrame {before : OwnedHeap} {after : Heap} {intervals reverse : Nat} {cursor : Value} {next : Option Int}
    (owned : ∀ address, cursor = .reference address → before.owners address = some (.privateStorage 21))
    (run : SourceDeletionNextRun intervals reverse cursor before.heap next after) : RebuildReturnFrame before ⟨after, before.owners⟩ := by
  cases run with
  | native mode nextRead =>
    cases cursor <;> simp [readSubscript] at mode
    rename_i address
    cases nextRead with
    | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
      exact returnTuple_graphArraySet_frame (owned address rfl) (by simp [RebuildReturnRegion]) advance
    | nativeDone => exact fun _ _ _ _ => ⟨rfl, rfl⟩
    | sortedYield mode yieldRead => cases mode
    | sortedDone mode receiver typed exhausted => cases mode
  | reverseKeys mode source indexRead nonnegative typed scan advance =>
    cases cursor <;> simp [readSubscript] at mode
    rename_i address
    exact returnTuple_graphArraySet_frame (owned address rfl) (by simp [RebuildReturnRegion]) advance

end LNF.Reducible.DfsD3

set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem returnTuple_deletionNoniterWrite_protectGraph {before : OwnedHeap} {after : Heap} {frames : List Nat} {frame : Nat} {name : String} {value : Value}
    (memory : DeletionCursorMemory before frames) (member : frame ∈ frames) (different : name ≠ "iter")
    (run : stringKeyWrite before.heap (.reference frame) name value = some after) :
    RebuildReturnFrame before ⟨after, before.owners⟩ ∧ DeletionCursorMemory ⟨after, before.owners⟩ frames :=
  ⟨returnTuple_graphStringWrite_frame (memory.owned frame member) run, deletionCursorMemory_noniterWrite memory different run⟩

private theorem returnTuple_sourceDeletionEnteredTail_graphFrame {before after : OwnedHeap} {tree children intervals reverse graph vc : Nat}
    {mode : Bool} {node : Int} {cursor : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (vcOwner : before.owners vc = some (.privateStorage 24))
    (run : SourceDeletionEnteredTailRun mode tree graph reverse vc node before cursor after) : RebuildReturnFrame before after := by
  cases run with
  | tree falseMode iterator => exact returnTuple_sourceDeletionIteratorCreate_graphFrame storage.core.live iterator
  | graph trueMode remove field capture clear iterator =>
    have first := returnTuple_graphNativeSet_frame vcOwner (by simp [RebuildReturnRegion]) remove
    have history := sourceNativeGraphSetRun_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) remove
    have current := maintainedHistory_projection storage history
    have second := returnTuple_sourceDeletionClear_graphFrame current (sourcePrimitiveHistory_succField storage succField history) clear
    have clearHistory := sourceDeletionClear_history current clear
    have third := returnTuple_sourceDeletionIteratorCreate_graphFrame (maintainedHistory_projection current clearHistory).core.live iterator
    exact returnTuple_graphPayloadFrame_trans first (returnTuple_graphPayloadFrame_trans second third)

private theorem returnTuple_sourceDeletionEntry_protectGraph {before after : OwnedHeap}
    {tree children intervals reverse graph ci vc visited stack frame : Nat} {node time nextTime : Int} {frames : List Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (privateMemory : DeletionPrivateMemory before ci vc visited stack)
    (memory : DeletionCursorMemory before frames) (member : frame ∈ frames)
    (run : SourceDeletionEntryRun tree intervals reverse graph ci vc visited frame node time before nextTime after) :
    RebuildReturnFrame before after ∧ DeletionCursorMemory after frames := by
  cases run with
  | ready => exact ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, memory⟩
  | enter read clock membership storeMode tail storeIterator =>
    have first := returnTuple_sourceDeletionEnterClock_graphFrame storage privateMemory.visitedOwned clock
    have h1 := sourceDeletionEnterClock_primitives storage clock
    have s1 := maintainedHistory_projection storage h1
    have field1 := sourcePrimitiveHistory_succField storage succField h1
    have p1 := deletionPrivateMemory_owners privateMemory (maintainedHistory_oldOwners storage h1)
    have m1 := deletionCursorMemory_primitives storage memory h1
    have second := returnTuple_deletionNoniterWrite_protectGraph m1 member (by decide) storeMode
    have h2 := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) (m1.owned frame member) storeMode
    have s2 := deletionEffect_storage s1 h2
    have field2 := deletionEffect_succField s1 field1 h2
    have third := returnTuple_sourceDeletionEnteredTail_graphFrame s2 field2 p1.vcOwned tail
    have h3 := sourceDeletionEnteredTail_history s2 tail
    have m3 := deletionCursorMemory_primitives s2 second.2 h3
    have fourth := returnTuple_graphStringWrite_frame (m3.owned frame member) storeIterator
    have finalMemory := deletionCursorMemory_stringWrite m3 (fun _ => sourceDeletionEnteredTail_cursorOwner tail) storeIterator
    exact ⟨returnTuple_graphPayloadFrame_trans first (returnTuple_graphPayloadFrame_trans second.1 (returnTuple_graphPayloadFrame_trans third fourth)), finalMemory⟩

private theorem returnTuple_sourceDeletionPending_protectGraph {before after : OwnedHeap}
    {tree children intervals reverse graph pred vc ci frame : Nat} {source target time : Int} {frames : List Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (ciOwner : before.owners ci = some privateWindowRole)
    (memory : DeletionCursorMemory before frames) (member : frame ∈ frames)
    (run : SourceDeletionPendingRun tree children intervals reverse pred vc ci frame source target time before after) :
    RebuildReturnFrame before after ∧ DeletionCursorMemory after frames := by
  cases run with
  | none => exact ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, memory⟩
  | different read clear triggerRead unequal => exact returnTuple_deletionNoniterWrite_protectGraph memory member (by decide) clear
  | @lastChild cleared finalHeap child read clear triggerRead empty highWrite =>
    have first := returnTuple_deletionNoniterWrite_protectGraph memory member (by decide) clear
    have effect := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) (memory.owned frame member) clear
    have current := deletionEffect_storage storage effect
    have second := returnTuple_graphArraySet_frame (before := ⟨cleared, before.owners⟩) ciOwner (by simp [RebuildReturnRegion, privateWindowRole]) highWrite
    have finalMemory := deletionCursorMemory_primitives current first.2 (.array (arraySet_mutation highWrite) (.done _))
    exact ⟨returnTuple_graphPayloadFrame_trans first.1 second, finalMemory⟩
  | locate read clear triggerRead nonempty positive rootRead selector storeTrigger storeRoot =>
    have first := returnTuple_deletionNoniterWrite_protectGraph memory member (by decide) clear
    have h1 := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) (memory.owned frame member) clear
    have s1 := deletionEffect_storage storage h1
    have second := returnTuple_sourceLocateNextTrigger_graphFrame s1 (deletionEffect_succField storage succField h1) selector
    have h2 := sourceLocateNextTrigger_maintainedHistory s1 selector
    have m2 := deletionCursorMemory_primitives s1 first.2 h2
    have third := returnTuple_deletionNoniterWrite_protectGraph m2 member (by decide) storeTrigger
    have fourth := returnTuple_deletionNoniterWrite_protectGraph third.2 member (by decide) storeRoot
    exact ⟨returnTuple_graphPayloadFrame_trans first.1 (returnTuple_graphPayloadFrame_trans second (returnTuple_graphPayloadFrame_trans third.1 fourth.1)), fourth.2⟩

end LNF.Reducible.DfsD3

set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem returnTuple_sourceDeletionPush_protectGraph {before after : OwnedHeap} {tree children intervals reverse graph stack frame : Nat}
    {node : Int} {trigger root : Option Int} {frames : List Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwner : before.owners stack = some (.privateStorage 22)) (memory : DeletionCursorMemory before frames)
    (run : SourceDeletionPushRun stack node trigger root before frame after) :
    RebuildReturnFrame before after ∧ DeletionCursorMemory after (frame :: frames) := by
  have full := run
  cases run with
  | push allocate append =>
    have first := returnTuple_graphPayloadFrame_allocate storage.core.live allocate
    have currentOwner := (allocateOwned_old_frame storage.core.live stackOwner allocate).2.trans stackOwner
    have second := returnTuple_graphArrayAppend_frame currentOwner (by simp [RebuildReturnRegion]) append
    have old := deletionCursorMemory_primitives storage memory (sourceDeletionPush_history full)
    have new := deletionCursorMemory_primitives (maintainedStorage_allocate storage allocate)
      (deletionFrameAllocation_cursorMemory allocate) (.array (arrayAppend_mutation _ _ _ _ append) (.done _))
    exact ⟨returnTuple_graphPayloadFrame_trans first second, deletionCursorMemory_cons new old⟩

private theorem returnTuple_sourceDeletionCandidate_protectGraph {before after : OwnedHeap}
    {tree children intervals reverse graph ci vc visited stack frame : Nat} {node child : Int} {newFrame : Option Nat} {frames : List Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (stackOwner : before.owners stack = some (.privateStorage 22)) (memory : DeletionCursorMemory before frames) (member : frame ∈ frames)
    (run : SourceDeletionCandidateRun tree intervals reverse graph ci vc visited stack frame node child before newFrame after) :
    RebuildReturnFrame before after ∧ DeletionCursorMemory after (newFrame.elim frames (fun address => address :: frames)) := by
  cases run with
  | graphAbsent => exact ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, memory⟩
  | graphVisited => exact ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, memory⟩
  | treeSkip => exact ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, memory⟩
  | graphPush mode memberRead visitedRead parentField parentRead remove add storePending triggerRead rootRead push =>
    have f1 := returnTuple_sourceTreeRemoveEdge_graphFrame storage succField remove
    have h1 := sourceTreeRemoveEdge_history storage remove
    have s1 := maintainedHistory_projection storage h1
    have field1 := sourcePrimitiveHistory_succField storage succField h1
    have f2 := returnTuple_sourceTreeAddEdge_graphFrame s1 field1 add
    have h2 := sourceTreeAddEdge_history s1 add
    have s2 := maintainedHistory_projection s1 h2
    have m2 := deletionCursorMemory_primitives storage memory (maintainedBackendHistory_trans h1 h2)
    have third := returnTuple_deletionNoniterWrite_protectGraph m2 member (by decide) storePending
    have h3 := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) (m2.owned frame member) storePending
    have fourth := returnTuple_sourceDeletionPush_protectGraph (deletionEffect_storage s2 h3) stackOwner third.2 push
    exact ⟨returnTuple_graphPayloadFrame_trans f1 (returnTuple_graphPayloadFrame_trans f2 (returnTuple_graphPayloadFrame_trans third.1 fourth.1)), fourth.2⟩
  | treePush mode included storePending triggerRead rootRead push =>
    have first := returnTuple_deletionNoniterWrite_protectGraph memory member (by decide) storePending
    have h1 := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) (memory.owned frame member) storePending
    have second := returnTuple_sourceDeletionPush_protectGraph (deletionEffect_storage storage h1) stackOwner first.2 push
    exact ⟨returnTuple_graphPayloadFrame_trans first.1 second.1, second.2⟩

private theorem returnTuple_sourceDeletionFinish_protectGraph {before after : OwnedHeap} {tree children intervals reverse graph ci vc visited stack frame : Nat}
    {rest : List Nat} {node time : Int} {result : DeletionStepResult}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (privateMemory : DeletionPrivateMemory before ci vc visited stack) (memory : DeletionCursorMemory before (frame :: rest))
    (run : SourceDeletionFinishRun intervals reverse ci stack frame rest node time before result after) :
    RebuildReturnFrame before after ∧ DeletionCursorMemory after (deletionResultFrames result) := by
  cases run with
  | last clock triggerRead rootRead pop empty restEmpty =>
    have f1 := returnTuple_sourceDeletionExitClock_graphFrame storage privateMemory.ciOwned clock
    have h1 := sourceDeletionExitClock_primitives storage clock
    have s1 := maintainedHistory_projection storage h1
    have m1 := deletionCursorMemory_primitives storage memory h1
    have stackOwner := maintainedHistory_oldOwners storage h1 _ _ privateMemory.stackOwned
    have f2 := returnTuple_graphArrayPop_frame stackOwner (by simp [RebuildReturnRegion]) pop
    have m2 := deletionCursorMemory_primitives s1 m1 (.array (rebuildArrayPop_mutation pop) (.done _))
    exact ⟨returnTuple_graphPayloadFrame_trans f1 f2, deletionCursorMemory_subset m2 (by intro address member; cases member)⟩
  | @parent clocked popped triggered rooted finalHeap nextTime trigger root parent others length clock triggerRead rootRead pop nonempty positive parentRead restParents storeTrigger storeRoot storeChild =>
    have f1 := returnTuple_sourceDeletionExitClock_graphFrame storage privateMemory.ciOwned clock
    have h1 := sourceDeletionExitClock_primitives storage clock
    have s1 := maintainedHistory_projection storage h1
    have m1 := deletionCursorMemory_primitives storage memory h1
    have stackOwner := maintainedHistory_oldOwners storage h1 _ _ privateMemory.stackOwned
    have f2 := returnTuple_graphArrayPop_frame stackOwner (by simp [RebuildReturnRegion]) pop
    have m2 := deletionCursorMemory_primitives s1 m1 (.array (rebuildArrayPop_mutation pop) (.done _))
    have restMemory : DeletionCursorMemory _ rest := deletionCursorMemory_subset m2 (by intro address member; exact List.mem_cons_of_mem frame member)
    have parentMember : parent ∈ rest := by simp [restParents]
    have third := returnTuple_deletionNoniterWrite_protectGraph restMemory parentMember (by decide) storeTrigger
    have fourth := returnTuple_deletionNoniterWrite_protectGraph third.2 parentMember (by decide) storeRoot
    have fifth := returnTuple_deletionNoniterWrite_protectGraph fourth.2 parentMember (by decide) storeChild
    exact ⟨returnTuple_graphPayloadFrame_trans f1 (returnTuple_graphPayloadFrame_trans f2 (returnTuple_graphPayloadFrame_trans third.1 (returnTuple_graphPayloadFrame_trans fourth.1 fifth.1))), fifth.2⟩

end LNF.Reducible.DfsD3

set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem returnTuple_sourceDeletionBody_protectGraph {before after : OwnedHeap}
    {tree children intervals reverse graph pred ci vc visited stack : Nat} {source target time : Int}
    {frames : List Nat} {result : DeletionStepResult}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (privateMemory : DeletionPrivateMemory before ci vc visited stack) (memory : DeletionCursorMemory before frames)
    (run : SourceDeletionBodyRun tree children intervals reverse graph pred ci vc visited stack source target frames time before result after) :
    RebuildReturnFrame before after ∧ DeletionCursorMemory after (deletionResultFrames result) := by
  cases run with
  | @yield frame rest entered pending advanced finalState node child nextTime cursor newFrame length frameList lengthRead positive header nodeRead entry childReturn iterator next candidate =>
    have member : frame ∈ frames := by simp [frameList]
    have first := returnTuple_sourceDeletionEntry_protectGraph storage succField privateMemory memory member entry
    have h1 := sourceDeletionEntry_effect storage (memory.owned _ member) entry
    have s1 := deletionEffect_storage storage h1
    have field1 := deletionEffect_succField storage succField h1
    have p1 := deletionPrivateMemory_owners privateMemory h1.2
    have second := returnTuple_sourceDeletionPending_protectGraph s1 field1 p1.ciOwned first.2 member childReturn
    have h2 := sourceDeletionPending_effect s1 (first.2.owned _ member) childReturn
    have s2 := deletionEffect_storage s1 h2
    have field2 := deletionEffect_succField s1 field1 h2
    have p2 := deletionPrivateMemory_owners p1 h2.2
    have third := returnTuple_sourceDeletionNext_graphFrame (fun address reference => second.2.iterators _ member address (by simpa [reference] using iterator)) next
    have h3 := sourceDeletionNext_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) next
    have s3 := maintainedHistory_projection s2 h3
    have m3 := deletionCursorMemory_primitives s2 second.2 h3
    have p3 := deletionPrivateMemory_owners p2 (maintainedHistory_oldOwners s2 h3)
    have fourth := returnTuple_sourceDeletionCandidate_protectGraph s3 (sourcePrimitiveHistory_succField s2 field2 h3) p3.stackOwned m3 member candidate
    exact ⟨returnTuple_graphPayloadFrame_trans first.1 (returnTuple_graphPayloadFrame_trans second.1 (returnTuple_graphPayloadFrame_trans third fourth.1)), fourth.2⟩
  | @exhausted frame rest entered pending advanced finalState node nextTime cursor result length frameList lengthRead positive header nodeRead entry childReturn iterator next finish =>
    have member : frame ∈ frames := by simp [frameList]
    have first := returnTuple_sourceDeletionEntry_protectGraph storage succField privateMemory memory member entry
    have h1 := sourceDeletionEntry_effect storage (memory.owned _ member) entry
    have s1 := deletionEffect_storage storage h1
    have field1 := deletionEffect_succField storage succField h1
    have p1 := deletionPrivateMemory_owners privateMemory h1.2
    have second := returnTuple_sourceDeletionPending_protectGraph s1 field1 p1.ciOwned first.2 member childReturn
    have h2 := sourceDeletionPending_effect s1 (first.2.owned _ member) childReturn
    have s2 := deletionEffect_storage s1 h2
    have p2 := deletionPrivateMemory_owners p1 h2.2
    have third := returnTuple_sourceDeletionNext_graphFrame (fun address reference => second.2.iterators _ member address (by simpa [reference] using iterator)) next
    have h3 := sourceDeletionNext_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) next
    have s3 := maintainedHistory_projection s2 h3
    have m3 := deletionCursorMemory_primitives s2 second.2 h3
    have p3 := deletionPrivateMemory_owners p2 (maintainedHistory_oldOwners s2 h3)
    have fourth := returnTuple_sourceDeletionFinish_protectGraph s3 p3 (by simpa [frameList] using m3) finish
    exact ⟨returnTuple_graphPayloadFrame_trans first.1 (returnTuple_graphPayloadFrame_trans second.1 (returnTuple_graphPayloadFrame_trans third fourth.1)), fourth.2⟩

private theorem returnTuple_sourceDeletionWhile_graphFrame {before after : OwnedHeap}
    {tree children intervals reverse graph pred ci vc visited stack : Nat} {source target time finalTime : Int}
    {frames : List Nat} {fallbackTrigger fallbackRoot trigger root : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (privateMemory : DeletionPrivateMemory before ci vc visited stack) (memory : DeletionCursorMemory before frames)
    (run : SourceDeletionWhileRun tree children intervals reverse graph pred ci vc visited stack source target fallbackTrigger fallbackRoot
      frames time before finalTime trigger root after) : RebuildReturnFrame before after := by
  induction run with
  | empty => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | resume body tail ih =>
    have first := returnTuple_sourceDeletionBody_protectGraph storage succField privateMemory memory body
    have effect := (sourceDeletionBody_effect storage memory.owned body).1
    have current := deletionEffect_storage storage effect
    have privateNext := deletionPrivateMemory_owners privateMemory effect.2
    exact returnTuple_graphPayloadFrame_trans first.1 (ih current (deletionEffect_succField storage succField effect) privateNext first.2)
  | returned body => exact (returnTuple_sourceDeletionBody_protectGraph storage succField privateMemory memory body).1

private theorem returnTuple_sourceDeletionInitialStack_graphFrame {before after : OwnedHeap} {node : Int} {trigger root : Option Int} {frame stack : Nat}
    (live : StorageLive before) (run : SourceDeletionInitialStackRun node trigger root before frame stack after) : RebuildReturnFrame before after := by
  cases run with
  | start allocateFrame allocateStack =>
    exact returnTuple_graphPayloadFrame_trans (returnTuple_graphPayloadFrame_allocate live allocateFrame)
      (returnTuple_graphPayloadFrame_allocate (allocateOwned_live live allocateFrame) allocateStack)

private theorem returnTuple_sourceDeletionHybrid_graphFrame {before after : OwnedHeap}
    {tree children intervals reverse graph pred ci vc visited : Nat} {source target node time finalTime : Int}
    {trigger root finalTrigger finalRoot : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (ciOwner : before.owners ci = some privateWindowRole) (vcOwner : before.owners vc = some (.privateStorage 24))
    (visitedOwner : before.owners visited = some privateVisitedRole)
    (run : SourceDeletionHybridRun tree children intervals reverse graph pred ci vc visited source target node time trigger root before
      finalTime finalTrigger finalRoot after) : RebuildReturnFrame before after := by
  cases run with
  | call start loop =>
    have first := returnTuple_sourceDeletionInitialStack_graphFrame storage.core.live start
    have history := sourceDeletionInitialStack_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) start
    have current := maintainedHistory_projection storage history
    have owners := maintainedHistory_oldOwners storage history
    have privateMemory : DeletionPrivateMemory _ ci vc visited _ :=
      ⟨owners _ _ ciOwner, owners _ _ vcOwner, owners _ _ visitedOwner, sourceDeletionInitialStack_stackOwner start⟩
    have frameMemory := sourceDeletionInitialStack_cursorMemory storage start
    exact returnTuple_graphPayloadFrame_trans first (returnTuple_sourceDeletionWhile_graphFrame current (sourcePrimitiveHistory_succField storage succField history) privateMemory frameMemory loop)

end LNF.Reducible.DfsD3

set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem returnTuple_graphArrayExtend_frame {before : OwnedHeap} {after : Heap} {address : Nat} {role : StorageRole} {values : List Value}
    (owned : before.owners address = some role) (excluded : ¬ RebuildReturnRegion role)
    (run : deletionArrayExtend before.heap address values = some after) : RebuildReturnFrame before ⟨after, before.owners⟩ := by
  cases typed : before.heap address <;> simp [deletionArrayExtend, typed] at run
  rename_i object
  cases object <;> try simp at run
  rw [← run]
  exact returnTuple_graphPayloadFrame_role (replaceOwned_roleFrame _ owned) excluded

private theorem returnTuple_sourceDeletionSubtreeLoop_graphFrame {before after : OwnedHeap} {tree children intervals reverse graph visit vc : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (visitOwner : before.owners visit = some (.privateStorage 23)) (vcOwner : before.owners vc = some (.privateStorage 24))
    (run : SourceDeletionSubtreeLoopRun tree visit vc before after) : RebuildReturnFrame before after := by
  induction run with
  | done => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | @step before after popped added extended node dictionary array values pop add field lookup typed extend tail ih =>
    have f1 := returnTuple_graphArrayPop_frame visitOwner (by simp [RebuildReturnRegion]) pop
    have s1 := maintainedStorage_array storage (rebuildArrayPop_mutation pop)
    have f2 := returnTuple_graphNativeSet_frame (before := ⟨popped, before.owners⟩) vcOwner (by simp [RebuildReturnRegion]) add
    have setHistory := sourceNativeGraphSetRun_history (before := ⟨popped, before.owners⟩) (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) add
    have s2 := maintainedHistory_projection s1 setHistory
    have f3 := returnTuple_graphArrayExtend_frame (before := ⟨added, before.owners⟩) visitOwner (by simp [RebuildReturnRegion]) extend
    have s3 := maintainedStorage_array s2 (deletionArrayExtend_mutation extend)
    exact returnTuple_graphPayloadFrame_trans f1 (returnTuple_graphPayloadFrame_trans f2 (returnTuple_graphPayloadFrame_trans f3 (ih s3 visitOwner vcOwner)))

theorem returnTuple_sourceDeletionSubtree_graphFrame {before after : OwnedHeap} {tree children intervals reverse graph vc : Nat} {target : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDeletionSubtreeRun tree target before vc after) : RebuildReturnFrame before after := by
  cases run with
  | call allocateVisit allocateVc loop =>
    have f1 := returnTuple_graphPayloadFrame_allocate storage.core.live allocateVisit
    have s1 := maintainedStorage_allocate storage allocateVisit
    have f2 := returnTuple_graphPayloadFrame_allocate s1.core.live allocateVc
    have s2 := maintainedStorage_allocate s1 allocateVc
    have visitOwner := (allocateOwned_old_frame s1.core.live (allocateOwned_new_role allocateVisit).1 allocateVc).2.trans (allocateOwned_new_role allocateVisit).1
    have vcOwner := (allocateOwned_new_role allocateVc).1
    exact returnTuple_graphPayloadFrame_trans f1 (returnTuple_graphPayloadFrame_trans f2 (returnTuple_sourceDeletionSubtreeLoop_graphFrame s2 visitOwner vcOwner loop))

private theorem returnTuple_sourceDeletionOuterWhile_graphFrame {before after : OwnedHeap}
    {tree children intervals reverse graph pred ci vc visited : Nat} {source target time : Int} {trigger root : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (ciOwner : before.owners ci = some privateWindowRole) (vcOwner : before.owners vc = some (.privateStorage 24))
    (visitedOwner : before.owners visited = some privateVisitedRole)
    (run : SourceDeletionOuterWhileRun tree children intervals reverse graph pred ci vc visited source target time trigger root before after) : RebuildReturnFrame before after := by
  induction run with
  | done => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | step lengthRead positive hybrid tail ih =>
    have first := returnTuple_sourceDeletionHybrid_graphFrame storage succField ciOwner vcOwner visitedOwner hybrid
    have effect := sourceDeletionHybrid_effect storage hybrid
    have current := deletionEffect_storage storage effect
    exact returnTuple_graphPayloadFrame_trans first (ih current (deletionEffect_succField storage succField effect)
      (effect.2 _ _ ciOwner) (effect.2 _ _ vcOwner) (effect.2 _ _ visitedOwner))

theorem returnTuple_sourceDeletionWhole_graphFrame {before after : OwnedHeap} {tree children intervals reverse graph pred : Nat} {source target : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceDeletionWholeRun tree children intervals reverse graph pred source target before after) : RebuildReturnFrame before after := by
  cases run with
  | returned allocateVisited parentField parentRead nonTree => exact returnTuple_graphPayloadFrame_allocate storage.core.live allocateVisited
  | active allocateVisited parentField parentRead remove subtreeRun lowRead allocateWindow timeRead selector loop =>
    have f1 := returnTuple_graphPayloadFrame_allocate storage.core.live allocateVisited
    have s1 := maintainedStorage_allocate storage allocateVisited
    have field1 := sourcePrimitiveHistory_succField storage succField (.allocate allocateVisited (.done _))
    have f2 := returnTuple_sourceTreeRemoveEdge_graphFrame s1 field1 remove
    have h2 := sourceTreeRemoveEdge_history s1 remove
    have s2 := maintainedHistory_projection s1 h2
    have field2 := sourcePrimitiveHistory_succField s1 field1 h2
    have f3 := returnTuple_sourceDeletionSubtree_graphFrame s2 subtreeRun
    have h3 := sourceDeletionSubtree_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) subtreeRun
    have s3 := maintainedHistory_projection s2 h3
    have field3 := sourcePrimitiveHistory_succField s2 field2 h3
    have vcOwner := sourceDeletionSubtree_vcOwner s2 subtreeRun
    have beforeSubtree := maintainedBackendHistory_trans h2 h3
    have visitedOwner := maintainedHistory_oldOwners s1 beforeSubtree _ _ (allocateOwned_new_role allocateVisited).1
    have f4 := returnTuple_graphPayloadFrame_allocate s3.core.live allocateWindow
    have h4 : MaintainedBackendHistory tree children intervals reverse graph _ _ := .allocate allocateWindow (.done _)
    have s4 := maintainedHistory_projection s3 h4
    have field4 := sourcePrimitiveHistory_succField s3 field3 h4
    have ciOwner := (allocateOwned_new_role allocateWindow).1
    have nextVc := maintainedHistory_oldOwners s3 h4 _ _ vcOwner
    have nextVisited := maintainedHistory_oldOwners s3 h4 _ _ visitedOwner
    have f5 := returnTuple_sourceLocateNextTrigger_graphFrame s4 field4 selector
    have h5 := sourceLocateNextTrigger_maintainedHistory s4 selector
    have s5 := maintainedHistory_projection s4 h5
    have owners := maintainedHistory_oldOwners s4 h5
    have f6 := returnTuple_sourceDeletionOuterWhile_graphFrame s5 (sourcePrimitiveHistory_succField s4 field4 h5)
      (owners _ _ ciOwner) (owners _ _ nextVc) (owners _ _ nextVisited) loop
    exact returnTuple_graphPayloadFrame_trans f1 (returnTuple_graphPayloadFrame_trans f2 (returnTuple_graphPayloadFrame_trans f3
      (returnTuple_graphPayloadFrame_trans f4 (returnTuple_graphPayloadFrame_trans f5 f6))))

end LNF.Reducible.DfsD3
