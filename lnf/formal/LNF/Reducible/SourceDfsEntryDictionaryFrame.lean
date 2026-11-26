module

import LNF.Reducible.SourceDfsRegistryDictionaryFrame
public import LNF.Reducible.SourceSelectorPrivateDataFrames

public section

/-! Exact native dictionary frames for actual entry startup and pending entry.
The current prefix memory is derived by the existing literal run projection;
these step lemmas impose no desired AFTER reads or native-label inverse. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem optionalTimestamp_registryDictionaryFrame {before after : OwnedHeap}
    {intervals reverse : Value} {node time : Int} {index dictionary : Nat} {enabled : Prop}
    {role : StorageRole} {entries : Int → Option Value} {order : List Int}
    (typed : before.heap dictionary = some (.dictionary entries order))
    (owned : before.owners dictionary = some role) (different : role ≠ .reverseDictionary)
    (storage : TimestampStorage before.owners before.heap intervals reverse)
    (run : OptionalTimestampRun intervals reverse node index time enabled before after) :
    after.heap dictionary = before.heap dictionary := by
  cases run with
  | skip => rfl
  | write enabled actual =>
    cases actual with
    | write lookup slot reverseWrite =>
      have first := arrayMutation_dictionary _ _ (arraySet_mutation slot) _ _ _ typed
      rw [storage.reverseReference] at reverseWrite
      exact (dictionaryWrite_other_owner_frame storage.reverseOwned owned different reverseWrite).trans first

theorem sourceEntryStart_registryDictionaryFrame [DecidableEq N]
    {layout : SourceLoopLayout N} {root target : N} {successors : N → List N}
    {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree : HybridTree N} {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)} {mode : Bool}
    {dictionary : Nat} {role : StorageRole} {entries : Int → Option Value} {order : List Int}
    (typed : before.storage.heap dictionary = some (.dictionary entries order))
    (owned : before.storage.owners dictionary = some role) (different : role ≠ .reverseDictionary)
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (frameRead : env "f" = some (.reference top.address))
    (nodeRead : env "u" = some (.integer (layout.children.label top.frame.node)))
    (run : SourceEntryStartRun before.storage env mode after next) :
    after.heap dictionary = before.storage.heap dictionary := by
  cases run with
  | @start visited timestamp flagged next visit time flag =>
    have actual : visitedInsert before.storage.heap (.reference layout.visited)
        (.integer (layout.children.label top.frame.node)) = some visited := by
      simpa [sourceVisitedStatement, memory.bindings.visited, nodeRead] using visit
    have first : visited dictionary = before.storage.heap dictionary := by
      rcases rebuildVisitedInsert_primitive actual with same | mutation
      · rw [same]
      · exact setMutation_dictionary mutation typed
    have visitedMemory := sourceLoopMemory_visit memory nodeRead visit
    obtain ⟨clock, optional, privateFrame⟩ := sourceEntryTimestamp_projection top.frame.node target visitedMemory.clock
      nodeRead visitedMemory.bindings.target time
    obtain ⟨storage⟩ := visitedMemory.clock.events.storage
    have second := optionalTimestamp_registryDictionaryFrame (before := (visitedLoopState before top.frame.node visited).storage) (first.trans typed) owned different storage optional
    obtain ⟨timestampMemory, locals⟩ := sourceLoopMemory_entryTimestamp visitedMemory nodeRead time
    have nextFrame := (locals "f" (by decide)).trans frameRead
    cases flag with
    | run treeRead actualFrame nodeRead targetRead ancestor store =>
      have same := Option.some.inj (actualFrame.symm.trans nextFrame)
      rw [same] at store
      exact (stringKeyWrite_dictionaryObjectFrame (second.trans (first.trans typed)) store).trans (second.trans first)

private theorem clear_dictionaryFrame [DecidableEq N] {layout : ChildLayout N} {parent : Nat}
    {root node : N} {address index dictionary : Nat} {before after : OwnedHeap} {tree result : HybridTree N}
    {role : StorageRole} {entries : Int → Option Value} {order : List Int}
    (typed : before.heap dictionary = some (.dictionary entries order))
    (owned : before.owners dictionary = some role)
    (notParent : role ≠ .parentDictionary) (notLevel : role ≠ .levelDictionary)
    (memory : GraphHierarchy before layout parent root tree)
    (run : HeapMutableClearRun layout root node address index before tree after result) :
    after.heap dictionary = before.heap dictionary := by
  induction run with
  | done => rfl
  | step read remove rest ih =>
    have first := treeRemoveWrite_registryDictionaryFrame typed owned notParent notLevel
      (graphHierarchy_parentOwner memory) memory.levelOwner remove
    exact (ih (first.trans typed) owned (graphHierarchy_afterRemove memory node _ _ remove)).trans first

theorem sourcePendingEntry_registryDictionaryFrame [DecidableEq N]
    {layout : SourceLoopLayout N} {root target node : N} {successors : N → List N}
    {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree result : HybridTree N} {slots : List (PrivateFrameSlot N)}
    {dictionary : Nat} {role : StorageRole} {entries : Int → Option Value} {order : List Int}
    (typed : before.storage.heap dictionary = some (.dictionary entries order))
    (owned : before.storage.owners dictionary = some role)
    (notReverse : role ≠ .reverseDictionary) (notParent : role ≠ .parentDictionary) (notLevel : role ≠ .levelDictionary)
    (storage : MaintainedBackendStorage before.storage layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (run : SourcePendingEntryRun layout root node before.storage env tree after next result) :
    after.heap dictionary = before.storage.heap dictionary := by
  cases run with
  | tree continues header pending start copy children =>
    cases slots with
    | nil => simp [sourceLoopHeader, memory.bindings.stack, bindHybridTop, arrayLastRead,
        memory.privateState.stack.array, privateStackValues] at header
    | cons top rest =>
      obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
      have first := sourceEntryStart_registryDictionaryFrame typed owned notReverse headMemory frameRead nodeRead start
      have startedStorage := sourceMaintainedHistory_projection storage (sourceEntryStart_sourceHistory storage headMemory frameRead nodeRead start)
      obtain ⟨startedMemory, guard, nextFrame, nextNode⟩ := sourceEntryStart_projection headMemory frameRead nodeRead start
      have startedOwner := owned
      rw [← sourceEntryStart_owners start] at startedOwner
      cases copy with
      | copy read allocate =>
        have second := (allocateOwned_old_frame startedStorage.core.live startedOwner allocate).1
        have write := children
        simp only [sourceChildrenStatement, nextFrame] at write
        exact (stringKeyWrite_dictionaryObjectFrame (second.trans (first.trans typed)) write).trans (second.trans first)
  | graph continues header pending start capture clear nonRoot copy children =>
    cases slots with
    | nil => simp [sourceLoopHeader, memory.bindings.stack, bindHybridTop, arrayLastRead,
        memory.privateState.stack.array, privateStackValues] at header
    | cons top rest =>
      obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
      have first := sourceEntryStart_registryDictionaryFrame typed owned notReverse headMemory frameRead nodeRead start
      have startedStorage := sourceMaintainedHistory_projection storage (sourceEntryStart_sourceHistory storage headMemory frameRead nodeRead start)
      obtain ⟨startedMemory, guard, nextFrame, nextNode⟩ := sourceEntryStart_projection headMemory frameRead nodeRead start
      have startedOwner := owned
      rw [← sourceEntryStart_owners start] at startedOwner
      have second := clear_dictionaryFrame (first.trans typed) startedOwner notParent notLevel startedMemory.hierarchy clear
      have clearedStorage := maintainedHistory_projection startedStorage (heapMutableClearRun_maintainedHistory startedStorage clear)
      have clearedOwner := startedOwner
      rw [← heapMutableClear_owners clear] at clearedOwner
      cases copy with
      | copy referenceRead cellRead setRead allocate =>
        have third := (allocateOwned_old_frame clearedStorage.core.live clearedOwner allocate).1
        have write := children
        simp only [sourceChildrenStatement, nextFrame] at write
        exact (stringKeyWrite_dictionaryObjectFrame (third.trans (second.trans (first.trans typed))) write).trans
          (third.trans (second.trans first))
end LNF.Reducible.DfsD3
