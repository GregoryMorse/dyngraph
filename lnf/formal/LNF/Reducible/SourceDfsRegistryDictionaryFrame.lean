module

public import LNF.Reducible.SourceCallerRollbackRowDomains

public section

/-! Exact native dictionary protection through actual Tree edits and insertion
startup. These frames are the finite dependency for caller row-key coverage;
semantic forward reads alone cannot prove protection of arbitrary native keys. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

private theorem removeCore_dictionaryFrame {owners : StorageOwners} {heap after : Heap}
    {tree : Value} {source target root : Int} {dictionary : Nat} {role : StorageRole}
    {entries : Int → Option Value} {order : List Int}
    (typed : heap dictionary = some (.dictionary entries order))
    (owned : owners dictionary = some role) (different : role ≠ .parentDictionary)
    (parentOwner : FieldStorageOwner owners heap tree "pred" .parentDictionary)
    (run : TreeRemoveCoreRun heap tree source target root after) : after dictionary = heap dictionary := by
  cases run with
  | virtualSkip => rfl
  | virtualErase header virtual rootRead present erase =>
    exact arrayMutation_dictionary _ _ (arrayRemove_mutation _ _ _ _ erase) _ _ _ typed
  | @real rootChildren parent h1 h2 final header nonVirtual rootRead append erase parentRead assign =>
    have first := arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _ typed
    have second := arrayMutation_dictionary _ _ (arrayRemove_mutation _ _ _ _ erase) _ _ _ (first.trans typed)
    have parentFrame := (arrayMutation_attribute_read _ _ (arrayRemove_mutation _ _ _ _ erase) tree "pred").trans
      (arrayMutation_attribute_read _ _ (arrayAppend_mutation _ _ _ _ append) tree "pred")
    obtain ⟨address,equal,parentOwned⟩ := parentOwner _ (parentFrame.symm.trans parentRead)
    rw [equal] at assign
    exact (dictionaryWrite_other_owner_frame parentOwned owned different assign).trans (second.trans first)

private theorem addCore_dictionaryFrame {owners : StorageOwners} {heap after : Heap}
    {tree : Value} {source target root : Int} {dictionary : Nat} {role : StorageRole}
    {entries : Int → Option Value} {order : List Int}
    (typed : heap dictionary = some (.dictionary entries order))
    (owned : owners dictionary = some role) (different : role ≠ .parentDictionary)
    (parentOwner : FieldStorageOwner owners heap tree "pred" .parentDictionary)
    (run : TreeAddCoreRun heap tree source target root after) : after dictionary = heap dictionary := by
  cases run with
  | virtualAppend header virtual rootRead append =>
    exact arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _ typed
  | @real successorDictionary rootChildren children parent h1 h2 final header nonVirtual successorRead rootRead erase childrenRead append parentRead assign =>
    have first := arrayMutation_dictionary _ _ (arrayRemove_mutation _ _ _ _ erase) _ _ _ typed
    have second := arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _ (first.trans typed)
    have parentFrame := (arrayMutation_attribute_read _ _ (arrayAppend_mutation _ _ _ _ append) tree "pred").trans
      (arrayMutation_attribute_read _ _ (arrayRemove_mutation _ _ _ _ erase) tree "pred")
    obtain ⟨address,equal,parentOwned⟩ := parentOwner _ (parentFrame.symm.trans parentRead)
    rw [equal] at assign
    exact (dictionaryWrite_other_owner_frame parentOwned owned different assign).trans (second.trans first)

private theorem level_dictionaryFrame {owners : StorageOwners} {heap after : Heap}
    {tree : Value} {dictionary : Nat} {role : StorageRole}
    {entries : Int → Option Value} {order : List Int}
    (typed : heap dictionary = some (.dictionary entries order))
    (owned : owners dictionary = some role) (different : role ≠ .levelDictionary)
    (levelOwner : FieldStorageOwner owners heap tree "level" .levelDictionary)
    (run : TreeLevelWriteRun tree heap after) : after dictionary = heap dictionary := by
  induction run with
  | done => rfl
  | @write heap receiver key value middle after fieldRead write rest ih =>
    obtain ⟨address,equal,levelOwned⟩ := levelOwner _ fieldRead
    rw [equal] at write
    have first := dictionaryWrite_other_owner_frame levelOwned owned different write
    have current := fieldStorageOwner_afterReadFrame levelOwner
      (dictionaryWrite_attribute_read _ _ _ _ _ tree "level" (by simpa [equal] using write))
    exact (ih (first.trans typed) current).trans first

theorem treeRemoveWrite_registryDictionaryFrame {owners : StorageOwners} {heap after : Heap}
    {tree : Value} {source target root : Int} {dictionary : Nat} {role : StorageRole}
    {entries : Int → Option Value} {order : List Int}
    (typed : heap dictionary = some (.dictionary entries order))
    (owned : owners dictionary = some role)
    (notParent : role ≠ .parentDictionary) (notLevel : role ≠ .levelDictionary)
    (parentOwner : FieldStorageOwner owners heap tree "pred" .parentDictionary)
    (levelOwner : FieldStorageOwner owners heap tree "level" .levelDictionary)
    (run : TreeRemoveWriteRun heap tree source target root after) : after dictionary = heap dictionary := by
  cases run with
  | run core depth =>
    have first := removeCore_dictionaryFrame typed owned notParent parentOwner core
    have current := fieldStorageOwner_afterReadFrame levelOwner (treeRemoveCore_attribute_frame "level" core)
    exact (level_dictionaryFrame (first.trans typed) owned notLevel current depth).trans first

theorem treeAddWrite_registryDictionaryFrame {owners : StorageOwners} {heap after : Heap}
    {tree : Value} {source target root : Int} {dictionary : Nat} {role : StorageRole}
    {entries : Int → Option Value} {order : List Int}
    (typed : heap dictionary = some (.dictionary entries order))
    (owned : owners dictionary = some role)
    (notParent : role ≠ .parentDictionary) (notLevel : role ≠ .levelDictionary)
    (parentOwner : FieldStorageOwner owners heap tree "pred" .parentDictionary)
    (levelOwner : FieldStorageOwner owners heap tree "level" .levelDictionary)
    (run : TreeAddWriteRun heap tree source target root after) : after dictionary = heap dictionary := by
  cases run with
  | run core depth =>
    have first := addCore_dictionaryFrame typed owned notParent parentOwner core
    have current := fieldStorageOwner_afterReadFrame levelOwner (treeAddCore_attribute_frame "level" core)
    exact (level_dictionaryFrame (first.trans typed) owned notLevel current depth).trans first

private theorem reparent_dictionaryFrame {owners : StorageOwners} {heap middle after : Heap}
    {tree : Value} {oldParent source target root : Int} {dictionary : Nat} {role : StorageRole}
    {entries : Int → Option Value} {order : List Int}
    (typed : heap dictionary = some (.dictionary entries order))
    (owned : owners dictionary = some role)
    (notParent : role ≠ .parentDictionary) (notLevel : role ≠ .levelDictionary)
    (parentOwner : FieldStorageOwner owners heap tree "pred" .parentDictionary)
    (levelOwner : FieldStorageOwner owners heap tree "level" .levelDictionary)
    (remove : TreeRemoveWriteRun heap tree oldParent target root middle)
    (add : TreeAddWriteRun middle tree source target root after) : after dictionary = heap dictionary := by
  have first := treeRemoveWrite_registryDictionaryFrame typed owned notParent notLevel parentOwner levelOwner remove
  have currentParent := fieldStorageOwner_afterReadFrame parentOwner (treeRemoveWrite_attribute_frame "pred" remove)
  have currentLevel := fieldStorageOwner_afterReadFrame levelOwner (treeRemoveWrite_attribute_frame "level" remove)
  exact (treeAddWrite_registryDictionaryFrame (first.trans typed) owned notParent notLevel currentParent currentLevel add).trans first

theorem sourceOuterStart_registryDictionaryFrame [DecidableEq N]
    {layout : SourceLoopLayout N} {root source target : N} {successors : N → List N}
    {pred : Nat} {before : OwnedHeap} {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    {after : SourceTreeEnvironment N}
    (storage : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) root successors)
    (reads : SourceOuterReads layout root source target before.heap env tree clock)
    (run : SourceOuterStartRun layout root source target before env tree after) :
    after.storage.heap layout.children.dictionary = before.heap layout.children.dictionary ∧
    after.storage.heap layout.intervals = before.heap layout.intervals := by
  have initial := callerGraphStorage_successors storage
  have joint := maintainedStorage_currentJoint initial rfl graphReads
  have memory := jointBackendStorage_outerMemory joint reads
  cases run with
  | start visit guard lca window reparent time call =>
    have first := sourceVisitedStart_existingObjects visit
    have visitedMemory := (sourceVisitedStart_projection memory visit).1
    obtain ⟨childEntries,childOrder,childTyped⟩ := memory.hierarchy.hierarchy.children.dictionaryTyped
    have childFirst := first _ _ childTyped
    obtain ⟨clockStorage⟩ := memory.events.storage
    have intervalAddress := Value.reference.inj clockStorage.intervalReference
    have intervalTyped : before.heap layout.intervals = some (.dictionary clockStorage.intervalEntries clockStorage.intervalOrder) := by
      simpa only [← intervalAddress,loopClockLayout] using clockStorage.intervalHeap
    have intervalFirst := first _ _ intervalTyped
    cases window with
    | build referenceRead sourceRead targetRead allocate =>
      have childSecond := (allocateOwned_old_frame visitedMemory.live visitedMemory.hierarchy.hierarchy.children.dictionaryOwned allocate).1
      have intervalSecond := (allocateOwned_old_frame visitedMemory.live (clockEvent_intervalOwner visitedMemory.events) allocate).1
      have windowMemory := sourceOuter_allocate visitedMemory allocate
      cases reparent with
      | run treeRead sourceRead targetRead rootRead parentField parentRead remove add =>
        have parentOwner := graphHierarchy_parentOwner windowMemory.hierarchy
        have levelOwner := windowMemory.hierarchy.levelOwner
        have childThird := reparent_dictionaryFrame (childSecond.trans (childFirst.trans childTyped))
          windowMemory.hierarchy.hierarchy.children.dictionaryOwned (by decide) (by decide) parentOwner levelOwner remove add
        have intervalSecond' := intervalSecond
        simp only [loopClockLayout] at intervalSecond'
        have intervalOwned := clockEvent_intervalOwner windowMemory.events
        simp only [loopClockLayout] at intervalOwned
        have intervalThird := reparent_dictionaryFrame (intervalSecond'.trans (intervalFirst.trans intervalTyped))
          intervalOwned (by decide) (by decide) parentOwner levelOwner remove add
        exact ⟨childThird.trans (childSecond.trans childFirst),intervalThird.trans (intervalSecond'.trans intervalFirst)⟩
end LNF.Reducible.DfsD3
