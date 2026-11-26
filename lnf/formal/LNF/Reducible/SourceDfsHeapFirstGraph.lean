module

public import LNF.Reducible.SourceDfsHeapHybridPrefix

public section

/-! Start the heap-coupled prefix from the SAME actual initial Tree calls.
    The current child/parent hierarchy is constructed, and the root comes from
    an actual LCA heap execution. First graph endpoint/earlier visits are outputs.
    Full private-record/caller/history and later graph suffix remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u
variable {N : Type u}

theorem treeRemoveCore_storageLive {owners : StorageOwners} {heap after : Heap} {tree : Value}
    {x y root : Int} (live : StorageLive ⟨heap, owners⟩) (run : TreeRemoveCoreRun heap tree x y root after) :
    StorageLive ⟨after, owners⟩ := by
  cases run with
  | virtualSkip => exact live
  | virtualErase header virtual rootRead present erase => exact arrayMutation_storageLive live (arrayRemove_mutation _ _ _ _ erase)
  | @real rootChildren dictionary h1 h2 after header nonVirtual rootRead append erase parentRead assign =>
    have one : StorageLive ⟨h1, owners⟩ := arrayMutation_storageLive live (arrayAppend_mutation _ _ _ _ append)
    have two : StorageLive ⟨h2, owners⟩ := arrayMutation_storageLive one (arrayRemove_mutation _ _ _ _ erase)
    exact dictionaryWrite_storageLive (state := ⟨h2, owners⟩) two assign

theorem treeAddCore_storageLive {owners : StorageOwners} {heap after : Heap} {tree : Value}
    {x y root : Int} (live : StorageLive ⟨heap, owners⟩) (run : TreeAddCoreRun heap tree x y root after) :
    StorageLive ⟨after, owners⟩ := by
  cases run with
  | virtualAppend header virtual rootRead append => exact arrayMutation_storageLive live (arrayAppend_mutation _ _ _ _ append)
  | @real successorDictionary rootChildren children dictionary h1 h2 after header nonVirtual successorRead rootRead erase childrenRead append parentRead assign =>
    have one : StorageLive ⟨h1, owners⟩ := arrayMutation_storageLive live (arrayRemove_mutation _ _ _ _ erase)
    have two : StorageLive ⟨h2, owners⟩ := arrayMutation_storageLive one (arrayAppend_mutation _ _ _ _ append)
    exact dictionaryWrite_storageLive (state := ⟨h2, owners⟩) two assign

theorem treeLevelWrite_storageLive {owners : StorageOwners} {heap after : Heap} {tree : Value}
    (live : StorageLive ⟨heap, owners⟩) (run : TreeLevelWriteRun tree heap after) : StorageLive ⟨after, owners⟩ := by
  induction run with
  | done => exact live
  | @write heap receiver key value middle after fieldRead write rest ih =>
    exact ih (dictionaryWrite_storageLive (state := ⟨heap, owners⟩) live write)

theorem treeRemoveWrite_storageLive {owners : StorageOwners} {heap after : Heap} {tree : Value}
    {x y root : Int} (live : StorageLive ⟨heap, owners⟩) (run : TreeRemoveWriteRun heap tree x y root after) :
    StorageLive ⟨after, owners⟩ := by
  cases run with
  | run core depth => exact treeLevelWrite_storageLive (treeRemoveCore_storageLive live core) depth

theorem treeAddWrite_storageLive {owners : StorageOwners} {heap after : Heap} {tree : Value}
    {x y root : Int} (live : StorageLive ⟨heap, owners⟩) (run : TreeAddWriteRun heap tree x y root after) :
    StorageLive ⟨after, owners⟩ := by
  cases run with
  | run core depth => exact treeLevelWrite_storageLive (treeAddCore_storageLive live core) depth

variable {V : Type u}

def jungleChildLayout {J : Jungle V} {heap : Heap} (memory : JungleMemory J heap)
    (dictionary : Nat) (cell : Option V → Nat) : ChildLayout (Option V) :=
  ⟨memory.label, memory.label_injective, memory.treeAddress, dictionary, cell⟩

theorem changedParent_attached [DecidableEq V] (J : Jungle V) (x y : V) :
    changedParent (jungleSourceParent J) (some y) (some x) = attachedSourceParent J x y := by
  funext node
  cases node with
  | none => simp [changedParent, jungleSourceParent, attachedSourceParent]
  | some node => by_cases same : node = y <;> simp [changedParent, jungleSourceParent, attachedSourceParent, attachedParent, same]

def attachedHeapTree [DecidableEq V] (J : Jungle V) (children : Option V → List (Option V))
    (x y : V) : HybridTree (Option V) :=
  ⟨attachedSourceParent J x y, initialNodeChildren children none (J.parent y) (some x) (some y)⟩

theorem initialAttached_hierarchy [DecidableEq V] {J : Jungle V} {owners : StorageOwners}
    {heap detached after : Heap} (memory : JungleMemory J heap) (dictionary : Nat) (cell : Option V → Nat)
    (children : Option V → List (Option V)) (x y : V)
    (childMemory : ChildMemory owners heap (jungleChildLayout memory dictionary cell)
      (encodedChildren (jungleChildLayout memory dictionary cell) children))
    (consistent : EncodedChildConsistency (jungleChildLayout memory dictionary cell) (jungleSourceParent J)
      (encodedChildren (jungleChildLayout memory dictionary cell) children))
    (unique : UniqueChildLists (encodedChildren (jungleChildLayout memory dictionary cell) children))
    (rootNil : memory.parents (memory.label none) = some .none)
    (typed : LevelDictionaryTyped heap (.reference memory.treeAddress))
    (rootOwner : FieldStorageOwner owners heap (.reference memory.treeAddress) "root_succ" .rootChildren)
    (parentOwner : FieldStorageOwner owners heap (.reference memory.treeAddress) "pred" .parentDictionary)
    (levelOwner : FieldStorageOwner owners heap (.reference memory.treeAddress) "level" .levelDictionary)
    (remove : TreeRemoveWriteRun heap (.reference memory.treeAddress) (memory.label (J.parent y))
      (memory.label (some y)) (memory.label none) detached)
    (add : TreeAddWriteRun detached (.reference memory.treeAddress) (memory.label (some x))
      (memory.label (some y)) (memory.label none) after) :
    HierarchyMemory ⟨after, owners⟩ (jungleChildLayout memory dictionary cell) memory.parentAddress (attachedHeapTree J children x y) ∧
    (∀ node child, child ∈ (attachedHeapTree J children x y).children node →
      (attachedHeapTree J children x y).parent child = some node) := by
  let layout := jungleChildLayout memory dictionary cell
  obtain ⟨afterChildren, afterConsistent, afterUnique⟩ := initialReparent_heap_childConsistency childMemory
    consistent unique none (J.parent y) (some x) (some y) rfl rootOwner parentOwner levelOwner remove add
  rw [encoded_initialNodeChildren, changedParent_attached] at afterConsistent
  rw [encoded_initialNodeChildren] at afterChildren
  have logicalConsistent := encodedChildConsistency_decoded afterConsistent
  obtain ⟨afterParent, labels, tree, parentDictionary⟩ := initialAttached_parentMemory memory x y rootNil typed remove add
  have parentField : readAttribute heap (.reference memory.treeAddress) "pred" = some (.reference memory.parentAddress) :=
    by simp [readAttribute, memory.tree_heap, memory.tree_parent]
  obtain ⟨parentAddress, referenceEqual, owned⟩ := parentOwner _ parentField
  have addressEqual : memory.parentAddress = parentAddress := Value.reference.inj referenceEqual
  refine ⟨⟨afterChildren, ?_, ?_, by simpa [addressEqual] using owned⟩, logicalConsistent⟩
  · simpa only [tree, parentDictionary, jungleChildLayout] using afterParent.attributeRead
  · intro node
    simpa only [labels, parentDictionary, jungleChildLayout, attachedHeapTree] using afterParent.reads node

theorem actualLca_initial_prefix_firstGraph [DecidableEq V] {J : Jungle V} {owners : StorageOwners}
    {heap detached attached : Heap} (memory : JungleMemory J heap) (dictionary : Nat) (cell : Option V → Nat)
    (children : Option V → List (Option V)) (x y : V) (intervals reverse : Value)
    (live : StorageLive ⟨heap, owners⟩)
    (childMemory : ChildMemory owners heap (jungleChildLayout memory dictionary cell)
      (encodedChildren (jungleChildLayout memory dictionary cell) children))
    (consistent : EncodedChildConsistency (jungleChildLayout memory dictionary cell) (jungleSourceParent J)
      (encodedChildren (jungleChildLayout memory dictionary cell) children))
    (unique : UniqueChildLists (encodedChildren (jungleChildLayout memory dictionary cell) children))
    (storage : TimestampStorage owners heap intervals reverse)
    (rootNil : memory.parents (memory.label none) = some .none)
    (typed : LevelDictionaryTyped heap (.reference memory.treeAddress))
    (rootOwner : FieldStorageOwner owners heap (.reference memory.treeAddress) "root_succ" .rootChildren)
    (parentOwner : FieldStorageOwner owners heap (.reference memory.treeAddress) "pred" .parentDictionary)
    (levelOwner : FieldStorageOwner owners heap (.reference memory.treeAddress) "level" .levelDictionary)
    (forwardCross : J.post (some x) < J.pre (some y)) (result : Value)
    (lca : HeapTreeLcaRun heap (.reference memory.treeAddress) (.integer (memory.label (some x)))
      (.integer (memory.label (some y))) result)
    (remove : TreeRemoveWriteRun heap (.reference memory.treeAddress) (memory.label (J.parent y))
      (memory.label (some y)) (memory.label none) detached)
    (add : TreeAddWriteRun detached (.reference memory.treeAddress) (memory.label (some x))
      (memory.label (some y)) (memory.label none) attached) :
    ∃ root, result = .integer (memory.label root) ∧
      ∀ (clock : HybridClock (Option V)) (state : HeapHybridState (Option V)) (middle : OwnedHeap),
        Reach (HeapHybridPrefixStep (jungleChildLayout memory dictionary cell) intervals reverse (some y))
          (heapHybridInitial ⟨attached, owners⟩ root clock) state →
        ∀ (frame : HybridFrame (Option V)) (rest : List (HybridFrame (Option V))),
          state.control.stack = frame :: rest → frame.children = none →
          EntryClockReads state.storage.heap (jungleChildLayout memory dictionary cell) intervals
            state.control.clock (some y) frame.node →
          OptionalTimestampRun intervals reverse (memory.label frame.node) 0 state.control.clock.time
            (state.control.clock.pre frame.node ≥ state.control.clock.pre (some y)) state.storage middle →
          HeapTreeAncestorRun middle.heap (.reference memory.treeAddress) (.integer (memory.label (some y)))
            (.integer (memory.label frame.node)) true →
          frame.node = some y ∧ some x ∈ state.control.visited ∧
            some x ∈ (hybridEntry state.control (some y) frame.node).visited ∧
            some y ∈ (hybridEntry state.control (some y) frame.node).visited := by
  obtain ⟨path, root, output, collect, seek⟩ := heapTreeLcaRun_parent
    (jungleParentMemory memory rootNil) (jungleRootMemory memory rootNil) (some x) (some y) result lca
  obtain ⟨hierarchy, logicalConsistent⟩ := initialAttached_hierarchy memory dictionary cell children x y
    childMemory consistent unique rootNil typed rootOwner parentOwner levelOwner remove add
  have attachedLive := treeAddWrite_storageLive (treeRemoveWrite_storageLive live remove) add
  let attachedClock := timestampStorage_afterTreeFrame storage
    (initialReparent_clockFrame childMemory none (J.parent y) (some x) (some y) rootOwner parentOwner levelOwner remove add)
  have initialFalse := attached_lca_initial_guard_false J x y forwardCross path root seek
  refine ⟨root, output, ?_⟩
  intro clock state middle run frame rest top pending clockReads time guard
  exact heapHybridPrefix_firstGraph attachedLive hierarchy attachedClock logicalConsistent
    (by simp [attachedHeapTree, attachedSourceParent, attachedParent]) initialFalse
    run frame rest top pending clockReads time guard

end LNF.Reducible.DfsD3
