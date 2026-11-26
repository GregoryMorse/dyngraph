module

public import LNF.Reducible.SourceDfsGraphInsertionFrame

public section

/-! Complete SAME-source helper graph payload protection. Actual current
    receiver metadata derives from source allocation/projection. Saved
    snapshot proofs are preserved; this separately protects graph5/6. -/

set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem graphArrayRemove_frame {before : OwnedHeap} {after : Heap} {address : Nat} {role : StorageRole} {value : Value}
    (owned : before.owners address = some role) (excluded : ¬ GraphPayloadRegion role)
    (run : arrayRemove before.heap (.reference address) value = some after) : GraphPayloadFrame before ⟨after, before.owners⟩ := by
  cases typed : before.heap address <;> simp [arrayRemove, typed] at run
  rename_i object
  cases object <;> try simp at run
  obtain ⟨present, equal⟩ := run
  rw [← equal]
  exact graphPayloadFrame_role (replaceOwned_roleFrame _ owned) excluded

theorem graphOrderedInsert_frame {before : OwnedHeap} {after : Heap} {address : Nat} {role : StorageRole}
    {method : OrderedTreeInsertion} {target : Int}
    (owned : before.owners address = some role) (excluded : ¬ GraphPayloadRegion role)
    (run : orderedTreeInsert before.heap (.reference address) method target = some after) : GraphPayloadFrame before ⟨after, before.owners⟩ := by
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
  exact graphPayloadFrame_role (replaceOwned_roleFrame _ owned) excluded

theorem treeRemoveCore_graphFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {source target root : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : TreeRemoveCoreRun before.heap (.reference tree) source target root after) : GraphPayloadFrame before ⟨after, before.owners⟩ := by
  cases run with
  | virtualSkip => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | virtualErase header virtual rootRead present erase =>
    obtain ⟨address, reference, owned⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
    rw [reference] at erase
    exact graphArrayRemove_frame owned (by simp [GraphPayloadRegion]) erase
  | @real rootChildren dictionary h1 h2 finalHeap header nonVirtual rootRead append erase parentRead assign =>
    have same := Option.some.inj (header.successorRead.symm.trans succField)
    have childRead := header.childrenRead
    rw [same] at rootRead childRead
    obtain ⟨rootAddress, rootValues, rootReference, rootOwner, rootTyped⟩ := storage.core.children.cells root _ rootRead
    obtain ⟨childAddress, childValues, childReference, childOwner, childTyped⟩ := storage.core.children.cells source _ childRead
    rw [rootReference] at append
    rw [childReference] at erase
    have first := graphArrayAppend_frame rootOwner (by simp [GraphPayloadRegion]) append
    have second := graphArrayRemove_frame (before := ⟨h1, before.owners⟩) childOwner (by simp [GraphPayloadRegion]) erase
    have current := maintainedStorage_array (maintainedStorage_array storage (arrayAppend_mutation _ _ _ _ append)) (arrayRemove_mutation _ _ _ _ erase)
    obtain ⟨parentAddress, parentReference, parentOwner⟩ := current.core.fields.fields "pred" .parentDictionary (by decide) _ parentRead
    rw [parentReference] at assign
    have third := graphDictionaryWrite_frame parentOwner (by simp [GraphPayloadRegion]) assign
    exact graphPayloadFrame_trans first (graphPayloadFrame_trans second third)

theorem treeAddCore_graphFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {source target root : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : TreeAddCoreRun before.heap (.reference tree) source target root after) : GraphPayloadFrame before ⟨after, before.owners⟩ := by
  cases run with
  | virtualAppend header virtual rootRead append =>
    obtain ⟨address, reference, owned⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
    rw [reference] at append
    exact graphArrayAppend_frame owned (by simp [GraphPayloadRegion]) append
  | real header nonVirtual successorRead rootRead erase childrenRead append parentRead assign =>
    have same := Option.some.inj (successorRead.symm.trans succField)
    rw [same] at rootRead childrenRead
    obtain ⟨rootAddress, rootValues, rootReference, rootOwner, rootTyped⟩ := storage.core.children.cells root _ rootRead
    rw [rootReference] at erase
    have first := graphArrayRemove_frame rootOwner (by simp [GraphPayloadRegion]) erase
    have removed := maintainedStorage_array storage (arrayRemove_mutation _ _ _ _ erase)
    obtain ⟨childAddress, childValues, childReference, childOwner, childTyped⟩ := removed.core.children.cells source _ childrenRead
    rw [childReference] at append
    have second := graphArrayAppend_frame childOwner (by simp [GraphPayloadRegion]) append
    have current := maintainedStorage_array removed (arrayAppend_mutation _ _ _ _ append)
    obtain ⟨parentAddress, parentReference, parentOwner⟩ := current.core.fields.fields "pred" .parentDictionary (by decide) _ parentRead
    rw [parentReference] at assign
    have third := graphDictionaryWrite_frame parentOwner (by simp [GraphPayloadRegion]) assign
    exact graphPayloadFrame_trans first (graphPayloadFrame_trans second third)

theorem sourceTreeRemoveEdge_graphFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {source target root : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceDefaultTreeRemoveEdgeRun before.heap tree source target root after) : GraphPayloadFrame before ⟨after, before.owners⟩ := by
  cases run with
  | returned body depthFalse checkFalse => exact treeRemoveCore_graphFrame storage succField body

theorem sourceTreeAddEdge_graphFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {source target root : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceDefaultTreeAddEdgeRun before.heap tree source target root after) : GraphPayloadFrame before ⟨after, before.owners⟩ := by
  cases run with
  | virtualReturn header virtual rootRead append => exact treeAddCore_graphFrame storage succField (.virtualAppend header virtual rootRead append)
  | realReturn different body depthFalse checkFalse => exact treeAddCore_graphFrame storage succField body

theorem sourceOrderedTreeAdd_graphFrame {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph : Nat} {source target root : Int} {method : OrderedTreeInsertion}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceDefaultOrderedTreeAddRun method before.heap tree source target root after) : GraphPayloadFrame before ⟨after, before.owners⟩ := by
  cases run with
  | virtualReturn header virtual rootField firstInsert firstSuccessors firstChildren erase secondSuccessors secondChildren secondInsert =>
    obtain ⟨rootAddress, rootReference, rootOwner⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootField
    rw [rootReference] at firstInsert
    have f1 := graphOrderedInsert_frame rootOwner (by simp [GraphPayloadRegion]) firstInsert
    have s1 := maintainedStorage_array storage (orderedTreeInsert_mutation firstInsert)
    have field1 := sourcePrimitiveHistory_succField storage succField (.array (orderedTreeInsert_mutation firstInsert) (.done _))
    have same1 := Option.some.inj (firstSuccessors.symm.trans field1)
    rw [same1] at firstChildren
    obtain ⟨address1, values1, reference1, owned1, typed1⟩ := s1.core.children.cells source _ firstChildren
    rw [reference1] at erase
    have f2 := graphArrayRemove_frame owned1 (by simp [GraphPayloadRegion]) erase
    have s2 := maintainedStorage_array s1 (arrayRemove_mutation _ _ _ _ erase)
    have field2 := sourcePrimitiveHistory_succField s1 field1 (.array (arrayRemove_mutation _ _ _ _ erase) (.done _))
    have same2 := Option.some.inj (secondSuccessors.symm.trans field2)
    rw [same2] at secondChildren
    obtain ⟨address2, values2, reference2, owned2, typed2⟩ := s2.core.children.cells source _ secondChildren
    rw [reference2] at secondInsert
    have f3 := graphOrderedInsert_frame owned2 (by simp [GraphPayloadRegion]) secondInsert
    exact graphPayloadFrame_trans f1 (graphPayloadFrame_trans f2 f3)
  | realReturn header nonVirtual firstSuccessors rootRead rootLookup erase secondSuccessors sourceLookup insert parentField parentWrite depthFalse checkFalse =>
    have same1 := Option.some.inj (firstSuccessors.symm.trans succField)
    rw [same1] at rootLookup
    obtain ⟨rootAddress, rootValues, rootReference, rootOwner, rootTyped⟩ := storage.core.children.cells root _ rootLookup
    rw [rootReference] at erase
    have f1 := graphArrayRemove_frame rootOwner (by simp [GraphPayloadRegion]) erase
    have s1 := maintainedStorage_array storage (arrayRemove_mutation _ _ _ _ erase)
    have field1 := sourcePrimitiveHistory_succField storage succField (.array (arrayRemove_mutation _ _ _ _ erase) (.done _))
    have same2 := Option.some.inj (secondSuccessors.symm.trans field1)
    rw [same2] at sourceLookup
    obtain ⟨address, values, reference, owned, typed⟩ := s1.core.children.cells source _ sourceLookup
    rw [reference] at insert
    have f2 := graphOrderedInsert_frame owned (by simp [GraphPayloadRegion]) insert
    have s2 := maintainedStorage_array s1 (orderedTreeInsert_mutation insert)
    obtain ⟨parentAddress, parentReference, parentOwner⟩ := s2.core.fields.fields "pred" .parentDictionary (by decide) _ parentField
    rw [parentReference] at parentWrite
    have f3 := graphDictionaryWrite_frame parentOwner (by simp [GraphPayloadRegion]) parentWrite
    exact graphPayloadFrame_trans f1 (graphPayloadFrame_trans f2 f3)

theorem sourceLocateNextTrigger_graphFrame {before after : OwnedHeap}
    {tree children intervals reverse graph pred vc : Nat} {source target nextTrigger nextRoot : Int} {trigger previousRoot : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceLocateNextTriggerRun tree children intervals reverse pred vc source target trigger previousRoot before nextTrigger nextRoot after) : GraphPayloadFrame before after := by
  cases run with
  | locate cacheAllocate selection reverseRead parentField parentRead remove add lca =>
    have f1 := graphPayloadFrame_allocate storage.core.live cacheAllocate
    have s1 := maintainedStorage_allocate storage cacheAllocate
    have field1 := sourcePrimitiveHistory_succField storage succField (.allocate cacheAllocate (.done _))
    have f2 := sourceTreeRemoveEdge_graphFrame s1 field1 remove
    have removes := sourceTreeRemoveEdge_history s1 remove
    have s2 := maintainedHistory_projection s1 removes
    have field2 := sourcePrimitiveHistory_succField s1 field1 removes
    have f3 := sourceOrderedTreeAdd_graphFrame s2 field2 add
    exact graphPayloadFrame_trans f1 (graphPayloadFrame_trans f2 f3)

end LNF.Reducible.DfsD3

set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem graphVisitedInsert_frame {before : OwnedHeap} {after : Heap} {visited : Nat} {node : Int}
    (owned : before.owners visited = some privateVisitedRole)
    (run : visitedInsert before.heap (.reference visited) (.integer node) = some after) : GraphPayloadFrame before ⟨after, before.owners⟩ := by
  have actual := run
  cases typed : before.heap visited <;> simp [visitedInsert, typed] at run
  rename_i object
  cases object <;> try simp at run
  exact graphPayloadFrame_role (visitedInsert_roleFrame typed owned actual) (by simp [GraphPayloadRegion, privateVisitedRole])

theorem graphNativeSet_frame {before : OwnedHeap} {after : Heap} {address : Nat} {role : StorageRole} {method : NativeGraphSetMethod} {node : Int}
    (owned : before.owners address = some role) (excluded : ¬ GraphPayloadRegion role)
    (run : SourceNativeGraphSetRun method before.heap (.reference address) node after) : GraphPayloadFrame before ⟨after, before.owners⟩ := by
  cases run with
  | addPresent => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | discardAbsent => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | addFresh => exact graphPayloadFrame_role (replaceOwned_roleFrame _ owned) excluded
  | removePresent => exact graphPayloadFrame_role (replaceOwned_roleFrame _ owned) excluded
  | discardPresent => exact graphPayloadFrame_role (replaceOwned_roleFrame _ owned) excluded

theorem timestampRun_graphFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph index : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : TimestampHeapRun (.reference intervals) (.reference reverse) node index time before.heap after) : GraphPayloadFrame before ⟨after, before.owners⟩ := by
  obtain ⟨clock⟩ := storage.core.clock
  cases run with
  | @write middle finalHeap cell lookup slot reverseWrite =>
    obtain ⟨address, reference, owned⟩ := clock.cellsOwned node cell lookup
    rw [reference] at slot
    have first := graphArraySet_frame owned (by simp [GraphPayloadRegion]) slot
    have current := maintainedStorage_array storage (arraySet_mutation slot)
    exact graphPayloadFrame_trans first (sourceReverseWrite_graphFrame current reverseWrite)

theorem optionalTimestamp_graphFrame {before after : OwnedHeap} {tree children intervals reverse graph index : Nat}
    {node time : Int} {enabled : Prop} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : OptionalTimestampRun (.reference intervals) (.reference reverse) node index time enabled before after) : GraphPayloadFrame before after := by
  cases run with
  | skip => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | write enabled actual => exact timestampRun_graphFrame storage actual

theorem sourceDeletionEnterClock_graphFrame {before after : OwnedHeap} {tree children intervals reverse graph ci vc visited : Nat}
    {node time nextTime : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners visited = some privateVisitedRole)
    (run : SourceDeletionEnterClockRun intervals reverse ci vc visited node time before nextTime after) : GraphPayloadFrame before after := by
  cases run with
  | enter visit guardRead clock =>
    have first := graphVisitedInsert_frame owned visit
    have visits := rebuildVisitedInsert_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) visit
    exact graphPayloadFrame_trans first (optionalTimestamp_graphFrame (maintainedHistory_projection storage visits) clock)

theorem sourceDeletionExitClock_graphFrame {before after : OwnedHeap} {tree children intervals reverse graph ci : Nat}
    {node time nextTime : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners ci = some privateWindowRole)
    (run : SourceDeletionExitClockRun intervals reverse ci node time before nextTime after) : GraphPayloadFrame before after := by
  cases run with
  | skip => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | @write timestamped finalHeap guardRead clock lowWrite =>
    have first := timestampRun_graphFrame storage clock
    have second := graphArraySet_frame (before := ⟨timestamped, before.owners⟩) owned (by simp [GraphPayloadRegion, privateWindowRole]) lowWrite
    exact graphPayloadFrame_trans first second

theorem sourceDeletionClear_graphFrame {heap after : Heap} {owners : StorageOwners} {tree children intervals reverse graph array index : Nat} {node root : Int}
    (storage : MaintainedBackendStorage ⟨heap, owners⟩ tree children intervals reverse graph)
    (succField : readAttribute heap (.reference tree) "succ" = some (.reference children))
    (run : SourceDeletionClearRun tree node root array index heap after) : GraphPayloadFrame ⟨heap, owners⟩ ⟨after, owners⟩ := by
  induction run with
  | done => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | step read remove tail ih =>
    have first := sourceTreeRemoveEdge_graphFrame storage succField remove
    have history := sourceTreeRemoveEdge_history storage remove
    exact graphPayloadFrame_trans first (ih (maintainedHistory_projection storage history) (sourcePrimitiveHistory_succField storage succField history))

theorem sourceDeletionIteratorCreate_graphFrame {before after : OwnedHeap} {tree graph reverse vc : Nat} {node : Int} {candidates : Bool} {cursor : Value}
    (live : StorageLive before)
    (run : SourceDeletionIteratorCreateRun candidates tree graph reverse vc node before cursor after) : GraphPayloadFrame before after := by
  cases run with
  | native source typed allocate => exact graphPayloadFrame_allocate live allocate
  | reverseKeys source typed allocate => exact graphPayloadFrame_allocate live allocate

theorem sourceDeletionNext_graphFrame {before : OwnedHeap} {after : Heap} {intervals reverse : Nat} {cursor : Value} {next : Option Int}
    (owned : ∀ address, cursor = .reference address → before.owners address = some (.privateStorage 21))
    (run : SourceDeletionNextRun intervals reverse cursor before.heap next after) : GraphPayloadFrame before ⟨after, before.owners⟩ := by
  cases run with
  | native mode nextRead =>
    cases cursor <;> simp [readSubscript] at mode
    rename_i address
    cases nextRead with
    | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
      exact graphArraySet_frame (owned address rfl) (by simp [GraphPayloadRegion]) advance
    | nativeDone => exact fun _ _ _ _ => ⟨rfl, rfl⟩
    | sortedYield mode yieldRead => cases mode
    | sortedDone mode receiver typed exhausted => cases mode
  | reverseKeys mode source indexRead nonnegative typed scan advance =>
    cases cursor <;> simp [readSubscript] at mode
    rename_i address
    exact graphArraySet_frame (owned address rfl) (by simp [GraphPayloadRegion]) advance

end LNF.Reducible.DfsD3

set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem deletionNoniterWrite_protectGraph {before : OwnedHeap} {after : Heap} {frames : List Nat} {frame : Nat} {name : String} {value : Value}
    (memory : DeletionCursorMemory before frames) (member : frame ∈ frames) (different : name ≠ "iter")
    (run : stringKeyWrite before.heap (.reference frame) name value = some after) :
    GraphPayloadFrame before ⟨after, before.owners⟩ ∧ DeletionCursorMemory ⟨after, before.owners⟩ frames :=
  ⟨graphStringWrite_frame (memory.owned frame member) run, deletionCursorMemory_noniterWrite memory different run⟩

theorem sourceDeletionEnteredTail_graphFrame {before after : OwnedHeap} {tree children intervals reverse graph vc : Nat}
    {mode : Bool} {node : Int} {cursor : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (vcOwner : before.owners vc = some (.privateStorage 24))
    (run : SourceDeletionEnteredTailRun mode tree graph reverse vc node before cursor after) : GraphPayloadFrame before after := by
  cases run with
  | tree falseMode iterator => exact sourceDeletionIteratorCreate_graphFrame storage.core.live iterator
  | graph trueMode remove field capture clear iterator =>
    have first := graphNativeSet_frame vcOwner (by simp [GraphPayloadRegion]) remove
    have history := sourceNativeGraphSetRun_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) remove
    have current := maintainedHistory_projection storage history
    have second := sourceDeletionClear_graphFrame current (sourcePrimitiveHistory_succField storage succField history) clear
    have clearHistory := sourceDeletionClear_history current clear
    have third := sourceDeletionIteratorCreate_graphFrame (maintainedHistory_projection current clearHistory).core.live iterator
    exact graphPayloadFrame_trans first (graphPayloadFrame_trans second third)

theorem sourceDeletionEntry_protectGraph {before after : OwnedHeap}
    {tree children intervals reverse graph ci vc visited stack frame : Nat} {node time nextTime : Int} {frames : List Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (privateMemory : DeletionPrivateMemory before ci vc visited stack)
    (memory : DeletionCursorMemory before frames) (member : frame ∈ frames)
    (run : SourceDeletionEntryRun tree intervals reverse graph ci vc visited frame node time before nextTime after) :
    GraphPayloadFrame before after ∧ DeletionCursorMemory after frames := by
  cases run with
  | ready => exact ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, memory⟩
  | enter read clock membership storeMode tail storeIterator =>
    have first := sourceDeletionEnterClock_graphFrame storage privateMemory.visitedOwned clock
    have h1 := sourceDeletionEnterClock_primitives storage clock
    have s1 := maintainedHistory_projection storage h1
    have field1 := sourcePrimitiveHistory_succField storage succField h1
    have p1 := deletionPrivateMemory_owners privateMemory (maintainedHistory_oldOwners storage h1)
    have m1 := deletionCursorMemory_primitives storage memory h1
    have second := deletionNoniterWrite_protectGraph m1 member (by decide) storeMode
    have h2 := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) (m1.owned frame member) storeMode
    have s2 := deletionEffect_storage s1 h2
    have field2 := deletionEffect_succField s1 field1 h2
    have third := sourceDeletionEnteredTail_graphFrame s2 field2 p1.vcOwned tail
    have h3 := sourceDeletionEnteredTail_history s2 tail
    have m3 := deletionCursorMemory_primitives s2 second.2 h3
    have fourth := graphStringWrite_frame (m3.owned frame member) storeIterator
    have finalMemory := deletionCursorMemory_stringWrite m3 (fun _ => sourceDeletionEnteredTail_cursorOwner tail) storeIterator
    exact ⟨graphPayloadFrame_trans first (graphPayloadFrame_trans second.1 (graphPayloadFrame_trans third fourth)), finalMemory⟩

theorem sourceDeletionPending_protectGraph {before after : OwnedHeap}
    {tree children intervals reverse graph pred vc ci frame : Nat} {source target time : Int} {frames : List Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (ciOwner : before.owners ci = some privateWindowRole)
    (memory : DeletionCursorMemory before frames) (member : frame ∈ frames)
    (run : SourceDeletionPendingRun tree children intervals reverse pred vc ci frame source target time before after) :
    GraphPayloadFrame before after ∧ DeletionCursorMemory after frames := by
  cases run with
  | none => exact ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, memory⟩
  | different read clear triggerRead unequal => exact deletionNoniterWrite_protectGraph memory member (by decide) clear
  | @lastChild cleared finalHeap child read clear triggerRead empty highWrite =>
    have first := deletionNoniterWrite_protectGraph memory member (by decide) clear
    have effect := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) (memory.owned frame member) clear
    have current := deletionEffect_storage storage effect
    have second := graphArraySet_frame (before := ⟨cleared, before.owners⟩) ciOwner (by simp [GraphPayloadRegion, privateWindowRole]) highWrite
    have finalMemory := deletionCursorMemory_primitives current first.2 (.array (arraySet_mutation highWrite) (.done _))
    exact ⟨graphPayloadFrame_trans first.1 second, finalMemory⟩
  | locate read clear triggerRead nonempty positive rootRead selector storeTrigger storeRoot =>
    have first := deletionNoniterWrite_protectGraph memory member (by decide) clear
    have h1 := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) (memory.owned frame member) clear
    have s1 := deletionEffect_storage storage h1
    have second := sourceLocateNextTrigger_graphFrame s1 (deletionEffect_succField storage succField h1) selector
    have h2 := sourceLocateNextTrigger_maintainedHistory s1 selector
    have m2 := deletionCursorMemory_primitives s1 first.2 h2
    have third := deletionNoniterWrite_protectGraph m2 member (by decide) storeTrigger
    have fourth := deletionNoniterWrite_protectGraph third.2 member (by decide) storeRoot
    exact ⟨graphPayloadFrame_trans first.1 (graphPayloadFrame_trans second (graphPayloadFrame_trans third.1 fourth.1)), fourth.2⟩

end LNF.Reducible.DfsD3

set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceDeletionPush_protectGraph {before after : OwnedHeap} {tree children intervals reverse graph stack frame : Nat}
    {node : Int} {trigger root : Option Int} {frames : List Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwner : before.owners stack = some (.privateStorage 22)) (memory : DeletionCursorMemory before frames)
    (run : SourceDeletionPushRun stack node trigger root before frame after) :
    GraphPayloadFrame before after ∧ DeletionCursorMemory after (frame :: frames) := by
  have full := run
  cases run with
  | push allocate append =>
    have first := graphPayloadFrame_allocate storage.core.live allocate
    have currentOwner := (allocateOwned_old_frame storage.core.live stackOwner allocate).2.trans stackOwner
    have second := graphArrayAppend_frame currentOwner (by simp [GraphPayloadRegion]) append
    have old := deletionCursorMemory_primitives storage memory (sourceDeletionPush_history full)
    have new := deletionCursorMemory_primitives (maintainedStorage_allocate storage allocate)
      (deletionFrameAllocation_cursorMemory allocate) (.array (arrayAppend_mutation _ _ _ _ append) (.done _))
    exact ⟨graphPayloadFrame_trans first second, deletionCursorMemory_cons new old⟩

theorem sourceDeletionCandidate_protectGraph {before after : OwnedHeap}
    {tree children intervals reverse graph ci vc visited stack frame : Nat} {node child : Int} {newFrame : Option Nat} {frames : List Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (stackOwner : before.owners stack = some (.privateStorage 22)) (memory : DeletionCursorMemory before frames) (member : frame ∈ frames)
    (run : SourceDeletionCandidateRun tree intervals reverse graph ci vc visited stack frame node child before newFrame after) :
    GraphPayloadFrame before after ∧ DeletionCursorMemory after (newFrame.elim frames (fun address => address :: frames)) := by
  cases run with
  | graphAbsent => exact ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, memory⟩
  | graphVisited => exact ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, memory⟩
  | treeSkip => exact ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, memory⟩
  | graphPush mode memberRead visitedRead parentField parentRead remove add storePending triggerRead rootRead push =>
    have f1 := sourceTreeRemoveEdge_graphFrame storage succField remove
    have h1 := sourceTreeRemoveEdge_history storage remove
    have s1 := maintainedHistory_projection storage h1
    have field1 := sourcePrimitiveHistory_succField storage succField h1
    have f2 := sourceTreeAddEdge_graphFrame s1 field1 add
    have h2 := sourceTreeAddEdge_history s1 add
    have s2 := maintainedHistory_projection s1 h2
    have m2 := deletionCursorMemory_primitives storage memory (maintainedBackendHistory_trans h1 h2)
    have third := deletionNoniterWrite_protectGraph m2 member (by decide) storePending
    have h3 := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) (m2.owned frame member) storePending
    have fourth := sourceDeletionPush_protectGraph (deletionEffect_storage s2 h3) stackOwner third.2 push
    exact ⟨graphPayloadFrame_trans f1 (graphPayloadFrame_trans f2 (graphPayloadFrame_trans third.1 fourth.1)), fourth.2⟩
  | treePush mode included storePending triggerRead rootRead push =>
    have first := deletionNoniterWrite_protectGraph memory member (by decide) storePending
    have h1 := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) (memory.owned frame member) storePending
    have second := sourceDeletionPush_protectGraph (deletionEffect_storage storage h1) stackOwner first.2 push
    exact ⟨graphPayloadFrame_trans first.1 second.1, second.2⟩

theorem sourceDeletionFinish_protectGraph {before after : OwnedHeap} {tree children intervals reverse graph ci vc visited stack frame : Nat}
    {rest : List Nat} {node time : Int} {result : DeletionStepResult}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (privateMemory : DeletionPrivateMemory before ci vc visited stack) (memory : DeletionCursorMemory before (frame :: rest))
    (run : SourceDeletionFinishRun intervals reverse ci stack frame rest node time before result after) :
    GraphPayloadFrame before after ∧ DeletionCursorMemory after (deletionResultFrames result) := by
  cases run with
  | last clock triggerRead rootRead pop empty restEmpty =>
    have f1 := sourceDeletionExitClock_graphFrame storage privateMemory.ciOwned clock
    have h1 := sourceDeletionExitClock_primitives storage clock
    have s1 := maintainedHistory_projection storage h1
    have m1 := deletionCursorMemory_primitives storage memory h1
    have stackOwner := maintainedHistory_oldOwners storage h1 _ _ privateMemory.stackOwned
    have f2 := graphArrayPop_frame stackOwner (by simp [GraphPayloadRegion]) pop
    have m2 := deletionCursorMemory_primitives s1 m1 (.array (rebuildArrayPop_mutation pop) (.done _))
    exact ⟨graphPayloadFrame_trans f1 f2, deletionCursorMemory_subset m2 (by intro address member; cases member)⟩
  | @parent clocked popped triggered rooted finalHeap nextTime trigger root parent others length clock triggerRead rootRead pop nonempty positive parentRead restParents storeTrigger storeRoot storeChild =>
    have f1 := sourceDeletionExitClock_graphFrame storage privateMemory.ciOwned clock
    have h1 := sourceDeletionExitClock_primitives storage clock
    have s1 := maintainedHistory_projection storage h1
    have m1 := deletionCursorMemory_primitives storage memory h1
    have stackOwner := maintainedHistory_oldOwners storage h1 _ _ privateMemory.stackOwned
    have f2 := graphArrayPop_frame stackOwner (by simp [GraphPayloadRegion]) pop
    have m2 := deletionCursorMemory_primitives s1 m1 (.array (rebuildArrayPop_mutation pop) (.done _))
    have restMemory : DeletionCursorMemory _ rest := deletionCursorMemory_subset m2 (by intro address member; exact List.mem_cons_of_mem frame member)
    have parentMember : parent ∈ rest := by simp [restParents]
    have third := deletionNoniterWrite_protectGraph restMemory parentMember (by decide) storeTrigger
    have fourth := deletionNoniterWrite_protectGraph third.2 parentMember (by decide) storeRoot
    have fifth := deletionNoniterWrite_protectGraph fourth.2 parentMember (by decide) storeChild
    exact ⟨graphPayloadFrame_trans f1 (graphPayloadFrame_trans f2 (graphPayloadFrame_trans third.1 (graphPayloadFrame_trans fourth.1 fifth.1))), fifth.2⟩

end LNF.Reducible.DfsD3

set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceDeletionBody_protectGraph {before after : OwnedHeap}
    {tree children intervals reverse graph pred ci vc visited stack : Nat} {source target time : Int}
    {frames : List Nat} {result : DeletionStepResult}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (privateMemory : DeletionPrivateMemory before ci vc visited stack) (memory : DeletionCursorMemory before frames)
    (run : SourceDeletionBodyRun tree children intervals reverse graph pred ci vc visited stack source target frames time before result after) :
    GraphPayloadFrame before after ∧ DeletionCursorMemory after (deletionResultFrames result) := by
  cases run with
  | @yield frame rest entered pending advanced finalState node child nextTime cursor newFrame length frameList lengthRead positive header nodeRead entry childReturn iterator next candidate =>
    have member : frame ∈ frames := by simp [frameList]
    have first := sourceDeletionEntry_protectGraph storage succField privateMemory memory member entry
    have h1 := sourceDeletionEntry_effect storage (memory.owned _ member) entry
    have s1 := deletionEffect_storage storage h1
    have field1 := deletionEffect_succField storage succField h1
    have p1 := deletionPrivateMemory_owners privateMemory h1.2
    have second := sourceDeletionPending_protectGraph s1 field1 p1.ciOwned first.2 member childReturn
    have h2 := sourceDeletionPending_effect s1 (first.2.owned _ member) childReturn
    have s2 := deletionEffect_storage s1 h2
    have field2 := deletionEffect_succField s1 field1 h2
    have p2 := deletionPrivateMemory_owners p1 h2.2
    have third := sourceDeletionNext_graphFrame (fun address reference => second.2.iterators _ member address (by simpa [reference] using iterator)) next
    have h3 := sourceDeletionNext_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) next
    have s3 := maintainedHistory_projection s2 h3
    have m3 := deletionCursorMemory_primitives s2 second.2 h3
    have p3 := deletionPrivateMemory_owners p2 (maintainedHistory_oldOwners s2 h3)
    have fourth := sourceDeletionCandidate_protectGraph s3 (sourcePrimitiveHistory_succField s2 field2 h3) p3.stackOwned m3 member candidate
    exact ⟨graphPayloadFrame_trans first.1 (graphPayloadFrame_trans second.1 (graphPayloadFrame_trans third fourth.1)), fourth.2⟩
  | @exhausted frame rest entered pending advanced finalState node nextTime cursor result length frameList lengthRead positive header nodeRead entry childReturn iterator next finish =>
    have member : frame ∈ frames := by simp [frameList]
    have first := sourceDeletionEntry_protectGraph storage succField privateMemory memory member entry
    have h1 := sourceDeletionEntry_effect storage (memory.owned _ member) entry
    have s1 := deletionEffect_storage storage h1
    have field1 := deletionEffect_succField storage succField h1
    have p1 := deletionPrivateMemory_owners privateMemory h1.2
    have second := sourceDeletionPending_protectGraph s1 field1 p1.ciOwned first.2 member childReturn
    have h2 := sourceDeletionPending_effect s1 (first.2.owned _ member) childReturn
    have s2 := deletionEffect_storage s1 h2
    have p2 := deletionPrivateMemory_owners p1 h2.2
    have third := sourceDeletionNext_graphFrame (fun address reference => second.2.iterators _ member address (by simpa [reference] using iterator)) next
    have h3 := sourceDeletionNext_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) next
    have s3 := maintainedHistory_projection s2 h3
    have m3 := deletionCursorMemory_primitives s2 second.2 h3
    have p3 := deletionPrivateMemory_owners p2 (maintainedHistory_oldOwners s2 h3)
    have fourth := sourceDeletionFinish_protectGraph s3 p3 (by simpa [frameList] using m3) finish
    exact ⟨graphPayloadFrame_trans first.1 (graphPayloadFrame_trans second.1 (graphPayloadFrame_trans third fourth.1)), fourth.2⟩

theorem sourceDeletionWhile_graphFrame {before after : OwnedHeap}
    {tree children intervals reverse graph pred ci vc visited stack : Nat} {source target time finalTime : Int}
    {frames : List Nat} {fallbackTrigger fallbackRoot trigger root : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (privateMemory : DeletionPrivateMemory before ci vc visited stack) (memory : DeletionCursorMemory before frames)
    (run : SourceDeletionWhileRun tree children intervals reverse graph pred ci vc visited stack source target fallbackTrigger fallbackRoot
      frames time before finalTime trigger root after) : GraphPayloadFrame before after := by
  induction run with
  | empty => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | resume body tail ih =>
    have first := sourceDeletionBody_protectGraph storage succField privateMemory memory body
    have effect := (sourceDeletionBody_effect storage memory.owned body).1
    have current := deletionEffect_storage storage effect
    have privateNext := deletionPrivateMemory_owners privateMemory effect.2
    exact graphPayloadFrame_trans first.1 (ih current (deletionEffect_succField storage succField effect) privateNext first.2)
  | returned body => exact (sourceDeletionBody_protectGraph storage succField privateMemory memory body).1

theorem sourceDeletionInitialStack_graphFrame {before after : OwnedHeap} {node : Int} {trigger root : Option Int} {frame stack : Nat}
    (live : StorageLive before) (run : SourceDeletionInitialStackRun node trigger root before frame stack after) : GraphPayloadFrame before after := by
  cases run with
  | start allocateFrame allocateStack =>
    exact graphPayloadFrame_trans (graphPayloadFrame_allocate live allocateFrame)
      (graphPayloadFrame_allocate (allocateOwned_live live allocateFrame) allocateStack)

theorem sourceDeletionHybrid_graphFrame {before after : OwnedHeap}
    {tree children intervals reverse graph pred ci vc visited : Nat} {source target node time finalTime : Int}
    {trigger root finalTrigger finalRoot : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (ciOwner : before.owners ci = some privateWindowRole) (vcOwner : before.owners vc = some (.privateStorage 24))
    (visitedOwner : before.owners visited = some privateVisitedRole)
    (run : SourceDeletionHybridRun tree children intervals reverse graph pred ci vc visited source target node time trigger root before
      finalTime finalTrigger finalRoot after) : GraphPayloadFrame before after := by
  cases run with
  | call start loop =>
    have first := sourceDeletionInitialStack_graphFrame storage.core.live start
    have history := sourceDeletionInitialStack_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) start
    have current := maintainedHistory_projection storage history
    have owners := maintainedHistory_oldOwners storage history
    have privateMemory : DeletionPrivateMemory _ ci vc visited _ :=
      ⟨owners _ _ ciOwner, owners _ _ vcOwner, owners _ _ visitedOwner, sourceDeletionInitialStack_stackOwner start⟩
    have frameMemory := sourceDeletionInitialStack_cursorMemory storage start
    exact graphPayloadFrame_trans first (sourceDeletionWhile_graphFrame current (sourcePrimitiveHistory_succField storage succField history) privateMemory frameMemory loop)

end LNF.Reducible.DfsD3

set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem graphArrayExtend_frame {before : OwnedHeap} {after : Heap} {address : Nat} {role : StorageRole} {values : List Value}
    (owned : before.owners address = some role) (excluded : ¬ GraphPayloadRegion role)
    (run : deletionArrayExtend before.heap address values = some after) : GraphPayloadFrame before ⟨after, before.owners⟩ := by
  cases typed : before.heap address <;> simp [deletionArrayExtend, typed] at run
  rename_i object
  cases object <;> try simp at run
  rw [← run]
  exact graphPayloadFrame_role (replaceOwned_roleFrame _ owned) excluded

theorem sourceDeletionSubtreeLoop_graphFrame {before after : OwnedHeap} {tree children intervals reverse graph visit vc : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (visitOwner : before.owners visit = some (.privateStorage 23)) (vcOwner : before.owners vc = some (.privateStorage 24))
    (run : SourceDeletionSubtreeLoopRun tree visit vc before after) : GraphPayloadFrame before after := by
  induction run with
  | done => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | @step before after popped added extended node dictionary array values pop add field lookup typed extend tail ih =>
    have f1 := graphArrayPop_frame visitOwner (by simp [GraphPayloadRegion]) pop
    have s1 := maintainedStorage_array storage (rebuildArrayPop_mutation pop)
    have f2 := graphNativeSet_frame (before := ⟨popped, before.owners⟩) vcOwner (by simp [GraphPayloadRegion]) add
    have setHistory := sourceNativeGraphSetRun_history (before := ⟨popped, before.owners⟩) (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) add
    have s2 := maintainedHistory_projection s1 setHistory
    have f3 := graphArrayExtend_frame (before := ⟨added, before.owners⟩) visitOwner (by simp [GraphPayloadRegion]) extend
    have s3 := maintainedStorage_array s2 (deletionArrayExtend_mutation extend)
    exact graphPayloadFrame_trans f1 (graphPayloadFrame_trans f2 (graphPayloadFrame_trans f3 (ih s3 visitOwner vcOwner)))

theorem sourceDeletionSubtree_graphFrame {before after : OwnedHeap} {tree children intervals reverse graph vc : Nat} {target : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDeletionSubtreeRun tree target before vc after) : GraphPayloadFrame before after := by
  cases run with
  | call allocateVisit allocateVc loop =>
    have f1 := graphPayloadFrame_allocate storage.core.live allocateVisit
    have s1 := maintainedStorage_allocate storage allocateVisit
    have f2 := graphPayloadFrame_allocate s1.core.live allocateVc
    have s2 := maintainedStorage_allocate s1 allocateVc
    have visitOwner := (allocateOwned_old_frame s1.core.live (allocateOwned_new_role allocateVisit).1 allocateVc).2.trans (allocateOwned_new_role allocateVisit).1
    have vcOwner := (allocateOwned_new_role allocateVc).1
    exact graphPayloadFrame_trans f1 (graphPayloadFrame_trans f2 (sourceDeletionSubtreeLoop_graphFrame s2 visitOwner vcOwner loop))

theorem sourceDeletionOuterWhile_graphFrame {before after : OwnedHeap}
    {tree children intervals reverse graph pred ci vc visited : Nat} {source target time : Int} {trigger root : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (ciOwner : before.owners ci = some privateWindowRole) (vcOwner : before.owners vc = some (.privateStorage 24))
    (visitedOwner : before.owners visited = some privateVisitedRole)
    (run : SourceDeletionOuterWhileRun tree children intervals reverse graph pred ci vc visited source target time trigger root before after) : GraphPayloadFrame before after := by
  induction run with
  | done => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | step lengthRead positive hybrid tail ih =>
    have first := sourceDeletionHybrid_graphFrame storage succField ciOwner vcOwner visitedOwner hybrid
    have effect := sourceDeletionHybrid_effect storage hybrid
    have current := deletionEffect_storage storage effect
    exact graphPayloadFrame_trans first (ih current (deletionEffect_succField storage succField effect)
      (effect.2 _ _ ciOwner) (effect.2 _ _ vcOwner) (effect.2 _ _ visitedOwner))

theorem sourceDeletionWhole_graphFrame {before after : OwnedHeap} {tree children intervals reverse graph pred : Nat} {source target : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceDeletionWholeRun tree children intervals reverse graph pred source target before after) : GraphPayloadFrame before after := by
  cases run with
  | returned allocateVisited parentField parentRead nonTree => exact graphPayloadFrame_allocate storage.core.live allocateVisited
  | active allocateVisited parentField parentRead remove subtreeRun lowRead allocateWindow timeRead selector loop =>
    have f1 := graphPayloadFrame_allocate storage.core.live allocateVisited
    have s1 := maintainedStorage_allocate storage allocateVisited
    have field1 := sourcePrimitiveHistory_succField storage succField (.allocate allocateVisited (.done _))
    have f2 := sourceTreeRemoveEdge_graphFrame s1 field1 remove
    have h2 := sourceTreeRemoveEdge_history s1 remove
    have s2 := maintainedHistory_projection s1 h2
    have field2 := sourcePrimitiveHistory_succField s1 field1 h2
    have f3 := sourceDeletionSubtree_graphFrame s2 subtreeRun
    have h3 := sourceDeletionSubtree_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) subtreeRun
    have s3 := maintainedHistory_projection s2 h3
    have field3 := sourcePrimitiveHistory_succField s2 field2 h3
    have vcOwner := sourceDeletionSubtree_vcOwner s2 subtreeRun
    have beforeSubtree := maintainedBackendHistory_trans h2 h3
    have visitedOwner := maintainedHistory_oldOwners s1 beforeSubtree _ _ (allocateOwned_new_role allocateVisited).1
    have f4 := graphPayloadFrame_allocate s3.core.live allocateWindow
    have h4 : MaintainedBackendHistory tree children intervals reverse graph _ _ := .allocate allocateWindow (.done _)
    have s4 := maintainedHistory_projection s3 h4
    have field4 := sourcePrimitiveHistory_succField s3 field3 h4
    have ciOwner := (allocateOwned_new_role allocateWindow).1
    have nextVc := maintainedHistory_oldOwners s3 h4 _ _ vcOwner
    have nextVisited := maintainedHistory_oldOwners s3 h4 _ _ visitedOwner
    have f5 := sourceLocateNextTrigger_graphFrame s4 field4 selector
    have h5 := sourceLocateNextTrigger_maintainedHistory s4 selector
    have s5 := maintainedHistory_projection s4 h5
    have owners := maintainedHistory_oldOwners s4 h5
    have f6 := sourceDeletionOuterWhile_graphFrame s5 (sourcePrimitiveHistory_succField s4 field4 h5)
      (owners _ _ ciOwner) (owners _ _ nextVc) (owners _ _ nextVisited) loop
    exact graphPayloadFrame_trans f1 (graphPayloadFrame_trans f2 (graphPayloadFrame_trans f3
      (graphPayloadFrame_trans f4 (graphPayloadFrame_trans f5 f6))))

end LNF.Reducible.DfsD3
