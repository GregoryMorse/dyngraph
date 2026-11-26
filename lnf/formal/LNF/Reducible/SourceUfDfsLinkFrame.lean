module

public import LNF.Reducible.SourceCallerInsertionDfs
import LNF.Reducible.SourceUfCallerRegistrationRestore

public section

/-! Necessary finite UF restore-input bridge. Exact original insertion proof
    structure is reused for roles90/91/92 allocated by prepared UF capture.
    Actual reachable receiver provenance, never generic history, protects them. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def UfLinkPayloadRegion : StorageRole → Prop
  | .privateStorage token => token ∈ [90,91,92]
  | _ => False

@[expose] def UfLinkPayloadFrame (before after : OwnedHeap) : Prop := StoredRegionFrame before after UfLinkPayloadRegion

private theorem ufLinkPayloadFrame_trans {before middle after : OwnedHeap}
    (first : UfLinkPayloadFrame before middle) (second : UfLinkPayloadFrame middle after) : UfLinkPayloadFrame before after :=
  storedRegionFrame_trans first second

private theorem ufLinkPayloadFrame_private {before after : OwnedHeap} (frame : PrivateStorageFrame before after) : UfLinkPayloadFrame before after := by
  intro address role owned member
  cases role <;> simp only [UfLinkPayloadRegion] at member
  exact frame _ _ owned

private theorem ufLinkPayloadFrame_allocate {before after : OwnedHeap} {address : Nat} {role : StorageRole} {object : Object}
    (live : StorageLive before) (run : allocateOwned before address role object = some after) : UfLinkPayloadFrame before after :=
  ufLinkPayloadFrame_private (privateStorageFrame_allocation live run)

private theorem ufLinkPayloadFrame_role {before : OwnedHeap} {after : Heap} {role : StorageRole}
    (frame : RoleHeapFrame before.owners before.heap after role) (excluded : ¬ UfLinkPayloadRegion role) :
    UfLinkPayloadFrame before ⟨after,before.owners⟩ := by
  apply storedRegionFrame_ofRole frame
  intro other member same
  subst other
  exact excluded member

end LNF.Reducible.DfsD3


/-! Literal probe private writes, stack mutations and set insertion produce
    saved payload frames from CURRENT receiver ownership and actual operations.
    Current ownership is supplied by reachable source memory in the full run. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem ufLinks_snapshotArrayAppend_frame {before : OwnedHeap} {after : Heap} {address : Nat} {role : StorageRole} {value : Value}
    (owned : before.owners address = some role) (excluded : ¬ UfLinkPayloadRegion role)
    (run : arrayAppend before.heap (.reference address) value = some after) : UfLinkPayloadFrame before ⟨after, before.owners⟩ := by
  have actual := run
  cases typed : before.heap address <;> simp [arrayAppend, typed] at run
  rename_i object
  cases object <;> try simp at run
  exact ufLinkPayloadFrame_role (arrayAppend_roleFrame typed owned actual) excluded

private theorem ufLinks_snapshotArrayPop_frame {before : OwnedHeap} {after : Heap} {address : Nat} {role : StorageRole} {value : Value}
    (owned : before.owners address = some role) (excluded : ¬ UfLinkPayloadRegion role)
    (run : arrayPopLast before.heap (.reference address) = some (value, after)) : UfLinkPayloadFrame before ⟨after, before.owners⟩ := by
  cases typed : before.heap address <;> simp [arrayPopLast, typed] at run
  rename_i object
  cases object <;> try simp at run
  rename_i values
  cases reversed : values.reverse <;> simp [reversed] at run
  obtain ⟨rfl, rfl⟩ := run
  exact ufLinkPayloadFrame_role (replaceOwned_roleFrame _ owned) excluded

private theorem ufLinks_snapshotStringWrite_frame {before : OwnedHeap} {after : Heap} {address : Nat} {key : String} {value : Value}
    (owned : before.owners address = some privateFrameRole)
    (run : stringKeyWrite before.heap (.reference address) key value = some after) : UfLinkPayloadFrame before ⟨after, before.owners⟩ := by
  obtain ⟨entries, order, typed⟩ := stringKeyWrite_beforeType run
  exact ufLinkPayloadFrame_role (stringKeyWrite_roleFrame typed owned run) (by simp [UfLinkPayloadRegion, privateFrameRole])

private theorem ufLinks_sourceSelectAndAdvance_snapshotFrame {before : OwnedHeap} {after : Heap} {env next : Environment} {address : Nat}
    (frameRead : env "f" = some (.reference address)) (owned : before.owners address = some privateFrameRole)
    (run : sourceSelectAndAdvance before.heap env = some (after, next)) : UfLinkPayloadFrame before ⟨after, before.owners⟩ := by
  cases childrenRead : stringKeyRead before.heap (.reference address) "children" <;>
    simp [sourceSelectAndAdvance, frameRead, childrenRead] at run
  rename_i receiver
  cases indexRead : stringKeyRead before.heap (.reference address) "idx" <;> simp [indexRead] at run
  rename_i index
  cases childRead : readSubscript before.heap receiver index <;> simp [childRead] at run
  rename_i child
  cases advance : privateFrameAdvanceHeap before.heap (.reference address) <;> simp [advance] at run
  obtain ⟨rfl, _⟩ := run
  cases previous : stringKeyRead before.heap (.reference address) "idx" <;> simp [privateFrameAdvanceHeap, previous] at advance
  rename_i value
  cases value <;> simp at advance
  exact ufLinks_snapshotStringWrite_frame owned advance

private theorem ufLinks_sourceModeStatement_snapshotFrame {before : OwnedHeap} {after : Heap} {env : Environment} {address : Nat} {mode : Bool}
    (frameRead : env "f" = some (.reference address)) (owned : before.owners address = some privateFrameRole)
    (run : SourceModeStatementRun before.heap env mode after) : UfLinkPayloadFrame before ⟨after, before.owners⟩ := by
  cases run with
  | run treeRead actualFrame nodeRead targetRead ancestor store =>
    have same := Option.some.inj (actualFrame.symm.trans frameRead)
    rw [same] at store
    exact ufLinks_snapshotStringWrite_frame owned store

private theorem ufLinks_sourceChildrenStatement_snapshotFrame {before : OwnedHeap} {after : Heap} {env : Environment} {address : Nat} {buffer : Value}
    (frameRead : env "f" = some (.reference address)) (owned : before.owners address = some privateFrameRole)
    (run : sourceChildrenStatement before.heap env buffer = some after) : UfLinkPayloadFrame before ⟨after, before.owners⟩ := by
  exact ufLinks_snapshotStringWrite_frame owned (by simpa [sourceChildrenStatement, frameRead] using run)

private theorem ufLinks_sourcePopStatement_snapshotFrame {before : OwnedHeap} {after : Heap} {env : Environment} {stack : Nat}
    (stackRead : env "stack" = some (.reference stack)) (owned : before.owners stack = some privateStackRole)
    (run : sourcePopStatement before.heap env = some after) : UfLinkPayloadFrame before ⟨after, before.owners⟩ := by
  obtain ⟨value, actual⟩ := sourcePopStatement_trace stackRead run
  exact ufLinks_snapshotArrayPop_frame owned (by simp [UfLinkPayloadRegion, privateStackRole]) actual

private theorem ufLinks_sourcePushStatement_snapshotFrame {before after : OwnedHeap} {env : Environment} {stack address : Nat}
    (live : StorageLive before) (stackRead : env "stack" = some (.reference stack))
    (owned : before.owners stack = some privateStackRole)
    (run : sourcePushStatement before env address = some after) : UfLinkPayloadFrame before after := by
  cases child : env "v" <;> simp [sourcePushStatement, stackRead, child] at run
  rename_i value
  cases allocate : allocateOwned before address privateFrameRole
      (.attributes (sourcePendingEntries value) ["u", "children", "idx", "in_graph_search"]) <;> simp [allocate] at run
  rename_i framed
  cases append : arrayAppend framed.heap (.reference stack) (.reference address) <;> simp [append] at run
  cases run
  have first := ufLinkPayloadFrame_allocate live allocate
  have current := (allocateOwned_old_frame live owned allocate).2.trans owned
  exact ufLinkPayloadFrame_trans first (ufLinks_snapshotArrayAppend_frame current (by simp [UfLinkPayloadRegion, privateStackRole]) append)

universe u
variable {N : Type u}

private theorem ufLinks_sourceVisitedStatement_snapshotFrame {layout : SourceLoopLayout N} {root target : N} {successors : N → List N}
    {before : HeapHybridState N} {after : Heap} {env : Environment} {tree : HybridTree N}
    {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (nodeRead : env "u" = some (.integer (layout.children.label top.frame.node)))
    (run : sourceVisitedStatement before.storage.heap env = some after) : UfLinkPayloadFrame before.storage ⟨after, before.storage.owners⟩ := by
  have actual : visitedInsert before.storage.heap (.reference layout.visited) (.integer (layout.children.label top.frame.node)) = some after := by
    simpa [sourceVisitedStatement, memory.bindings.visited, nodeRead] using run
  obtain ⟨values, typed, member⟩ := memory.privateState.visited.representation
  exact ufLinkPayloadFrame_role (visitedInsert_roleFrame typed memory.privateState.visited.owned actual)
    (by simp [UfLinkPayloadRegion, privateVisitedRole])

end LNF.Reducible.DfsD3


/-! Every actual pending insertion branch protects saved PAYLOADS. Receiver
    metadata comes from prior source memory/operations, not future certificates.
    Tree-mode and graph-mode clear/copy/store retain exact source sequencing. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

private theorem ufLinks_heapMutableClear_snapshotFrame [DecidableEq N] {layout : ChildLayout N} {parent : Nat} {root node : N}
    {address index : Nat} {before after : OwnedHeap} {tree result : HybridTree N}
    (memory : GraphHierarchy before layout parent root tree)
    (run : HeapMutableClearRun layout root node address index before tree after result) : UfLinkPayloadFrame before after := by
  induction run with
  | done => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | step read remove rest ih =>
    have clock := treeRemoveWrite_clockFrame memory.hierarchy.children root node _ memory.rootOwner
      (graphHierarchy_parentOwner memory) memory.levelOwner remove
    have first := ufLinkPayloadFrame_private (privateStorageFrame_tree clock)
    exact ufLinkPayloadFrame_trans first (ih (graphHierarchy_afterRemove memory node _ _ remove))

private theorem ufLinks_heapChildCopy_snapshotFrame {before after : OwnedHeap} {token address : Nat} {receiver : Value} {node : Int} {values : List Value}
    (live : StorageLive before) (run : HeapChildCopyRun before receiver node token address values after) : UfLinkPayloadFrame before after := by
  cases run with
  | copy read allocate => exact ufLinkPayloadFrame_allocate live allocate

private theorem ufLinks_heapGraphCopy_snapshotFrame {before after : OwnedHeap} {address : Nat} {env : Environment} {node : Int} {values : List Value}
    (live : StorageLive before) (run : HeapGraphCopyRun before env node address values after) : UfLinkPayloadFrame before after := by
  cases run with
  | copy referenceRead cellRead setRead allocate => exact ufLinkPayloadFrame_allocate live allocate

private theorem ufLinks_sourceEntryStart_snapshotFrame [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree : HybridTree N} {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)} {mode : Bool}
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (frameRead : env "f" = some (.reference top.address))
    (nodeRead : env "u" = some (.integer (layout.children.label top.frame.node)))
    (run : SourceEntryStartRun before.storage env mode after next) : UfLinkPayloadFrame before.storage after := by
  cases run with
  | start visit time flag =>
    have first := ufLinks_sourceVisitedStatement_snapshotFrame memory nodeRead visit
    have visitedMemory := sourceLoopMemory_visit memory nodeRead visit
    have second := ufLinkPayloadFrame_private (sourceEntryTimestamp_projection top.frame.node target visitedMemory.clock
      nodeRead visitedMemory.bindings.target time).2.2
    obtain ⟨timestampMemory, locals⟩ := sourceLoopMemory_entryTimestamp visitedMemory nodeRead time
    have nextFrame := (locals "f" (by decide)).trans frameRead
    have currentOwner := (timestampMemory.privateState.stack.frames top (by simp)).owned
    have third := ufLinks_sourceModeStatement_snapshotFrame nextFrame currentOwner flag
    exact ufLinkPayloadFrame_trans first (ufLinkPayloadFrame_trans second third)

private theorem ufLinks_sourcePendingEntry_snapshotFrame [DecidableEq N] {layout : SourceLoopLayout N} {root target node : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree result : HybridTree N} {slots : List (PrivateFrameSlot N)}
    (storage : MaintainedBackendStorage before.storage layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (run : SourcePendingEntryRun layout root node before.storage env tree after next result) : UfLinkPayloadFrame before.storage after := by
  cases run with
  | @tree head next started copied heap address values continues header pending start copy children =>
    cases slots with
    | nil => simp [sourceLoopHeader, memory.bindings.stack, bindHybridTop, arrayLastRead,
        memory.privateState.stack.array, privateStackValues] at header
    | cons top rest =>
      obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
      have first := ufLinks_sourceEntryStart_snapshotFrame headMemory frameRead nodeRead start
      have startedStorage := sourceMaintainedHistory_projection storage (sourceEntryStart_sourceHistory storage headMemory frameRead nodeRead start)
      obtain ⟨startedMemory, guard, nextFrame, nextNode⟩ := sourceEntryStart_projection headMemory frameRead nodeRead start
      have second := ufLinks_heapChildCopy_snapshotFrame startedStorage.core.live copy
      have original := (headMemory.privateState.stack.frames top (by simp)).owned
      have startedOwner : started.owners top.address = some privateFrameRole := by rw [sourceEntryStart_owners start]; exact original
      have copiedOwner := heapChildCopy_oldOwner startedStorage.core.live startedOwner copy
      have third := ufLinks_sourceChildrenStatement_snapshotFrame nextFrame copiedOwner children
      exact ufLinkPayloadFrame_trans first (ufLinkPayloadFrame_trans second third)
  | @graph head next started cleared copied result heap captureAddress address values continues header pending start capture clear nonRoot copy children =>
    cases slots with
    | nil => simp [sourceLoopHeader, memory.bindings.stack, bindHybridTop, arrayLastRead,
        memory.privateState.stack.array, privateStackValues] at header
    | cons top rest =>
      obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
      have first := ufLinks_sourceEntryStart_snapshotFrame headMemory frameRead nodeRead start
      have startedStorage := sourceMaintainedHistory_projection storage (sourceEntryStart_sourceHistory storage headMemory frameRead nodeRead start)
      obtain ⟨startedMemory, guard, nextFrame, nextNode⟩ := sourceEntryStart_projection headMemory frameRead nodeRead start
      have second := ufLinks_heapMutableClear_snapshotFrame startedMemory.hierarchy clear
      have clearedStorage := maintainedHistory_projection startedStorage (heapMutableClearRun_maintainedHistory startedStorage clear)
      have third := ufLinks_heapGraphCopy_snapshotFrame clearedStorage.core.live copy
      have original := (headMemory.privateState.stack.frames top (by simp)).owned
      have clearedOwner : cleared.owners top.address = some privateFrameRole := by
        rw [heapMutableClear_owners clear, sourceEntryStart_owners start]; exact original
      have copiedOwner := heapGraphCopy_oldOwner clearedStorage.core.live clearedOwner copy
      have fourth := ufLinks_sourceChildrenStatement_snapshotFrame nextFrame copiedOwner children
      exact ufLinkPayloadFrame_trans first (ufLinkPayloadFrame_trans second (ufLinkPayloadFrame_trans third fourth))

end LNF.Reducible.DfsD3


/-! Complete literal insertion loop preserves snapshot PAYLOADS along actual
    reachable prefixes. Current source memory is produced by existing source
    projection; generic history is used for metadata, never heap protection. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u
variable {N : Type u}

private theorem ufLinks_sourceEncodedReparent_snapshotFrame [DecidableEq N] {layout : SourceLoopLayout N}
    {root target node child oldParent : N} {successors : N → List N}
    {before : HeapHybridState N} {after : Heap} {env : Environment} {tree : HybridTree N} {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (run : SourceEncodedReparentRun layout root node child oldParent before.storage.heap env after) :
    UfLinkPayloadFrame before.storage ⟨after, before.storage.owners⟩ := by
  cases run with
  | run treeRead nodeRead childRead rootRead parentField parentRead remove add =>
    exact ufLinkPayloadFrame_private (privateStorageFrame_tree
      (initialReparent_clockFrame memory.hierarchy.hierarchy.children root oldParent node child
        memory.hierarchy.rootOwner (graphHierarchy_parentOwner memory.hierarchy) memory.hierarchy.levelOwner remove add))

private theorem ufLinks_sourceWidenStatement_snapshotFrame {layout : SourceLoopLayout N} {root target node : N}
    {successors : N → List N} {before : HeapHybridState N} {after : Heap} {env : Environment}
    {tree : HybridTree N} {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (childRead : env "v" = some (.integer (layout.children.label node)))
    (run : sourceWidenStatement before.storage.heap env = some after) : UfLinkPayloadFrame before.storage ⟨after, before.storage.owners⟩ := by
  have actual : clockWindowWidenStatement before.storage.heap env ((loopClockLayout layout).label node) = some after := by
    simpa [sourceWidenStatement, childRead, loopClockLayout] using run
  exact ufLinkPayloadFrame_role (clockWindowWiden_projection memory.clock node actual).2
    (by simp [UfLinkPayloadRegion, privateWindowRole])

private theorem ufLinks_sourceLiteralTail_snapshotFrame [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree result : HybridTree N} {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)} {nodes : List N}
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (frameRead : env "f" = some (.reference top.address))
    (nodeRead : env "u" = some (.integer (layout.children.label top.frame.node)))
    (initialized : top.frame.children = some nodes)
    (run : SourceLiteralTailRun layout root before.storage env tree after next result) : UfLinkPayloadFrame before.storage after := by
  have topMemory := memory.privateState.stack.frames top (by simp)
  cases run with
  | finish finished exit pop =>
    have privateFrame := (sourceExitTimestamp_projection top.frame.node (rest.map (fun slot => slot.frame)) memory.clock nodeRead exit).2.2
    have first := ufLinkPayloadFrame_private privateFrame
    have locals := sourceExitTimestamp_locals top.frame.node memory.clock nodeRead exit
    have currentStack := privateStack_afterFrame memory.privateState.stack privateFrame
    have second := ufLinks_sourcePopStatement_snapshotFrame ((locals "stack" (by decide)).trans memory.bindings.stack) currentStack.owned pop
    exact ufLinkPayloadFrame_trans first second
  | skip finished select excluded => exact ufLinks_sourceSelectAndAdvance_snapshotFrame frameRead topMemory.owned select
  | treePush finished select mode allowed push =>
    have first := ufLinks_sourceSelectAndAdvance_snapshotFrame frameRead topMemory.owned select
    obtain ⟨child, selected, childRead, selectedMemory, filter, nodeFrame⟩ := sourceLoopMemory_selection memory initialized frameRead select
    exact ufLinkPayloadFrame_trans first
      (ufLinks_sourcePushStatement_snapshotFrame selectedMemory.live selectedMemory.bindings.stack selectedMemory.privateState.stack.owned push)
  | graphPush finished select mode allowed reparent widen push =>
    have first := ufLinks_sourceSelectAndAdvance_snapshotFrame frameRead topMemory.owned select
    obtain ⟨child, selected, childRead, selectedMemory, filter, nodeFrame⟩ := sourceLoopMemory_selection memory initialized frameRead select
    have actualChild := by
      cases reparent with
      | run treeRead nodeRead childRead rootRead parentField parentRead remove add => exact childRead
    have second := ufLinks_sourceEncodedReparent_snapshotFrame selectedMemory reparent
    have reparentMemory := sourceLoopMemory_encodedReparent selectedMemory reparent
    have third := ufLinks_sourceWidenStatement_snapshotFrame reparentMemory actualChild widen
    have widenedMemory := sourceLoopMemory_widen reparentMemory actualChild widen
    have fourth := ufLinks_sourcePushStatement_snapshotFrame widenedMemory.live widenedMemory.bindings.stack widenedMemory.privateState.stack.owned push
    exact ufLinkPayloadFrame_trans first (ufLinkPayloadFrame_trans second (ufLinkPayloadFrame_trans third fourth))

private theorem ufLinks_sourceInitializedEffect_snapshotFrame [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree result : HybridTree N} {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (run : SourceInitializedEffectRun layout root before.storage env tree after next result) : UfLinkPayloadFrame before.storage after := by
  obtain ⟨head, continues, header, pending, tail⟩ := sourceInitializedEffect_literalTail run
  cases slots with
  | nil => simp [sourceLoopHeader, memory.bindings.stack, bindHybridTop, arrayLastRead,
      memory.privateState.stack.array, privateStackValues] at header
  | cons top rest =>
    obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
    have topMemory := headMemory.privateState.stack.frames top (by simp)
    have initialized : ∃ nodes, top.frame.children = some nodes := by
      cases children : top.frame.children with
      | none =>
        have noneRead := (privateFrame_pending_iff topMemory).mpr children
        simp [sourceFramePending, frameRead, noneRead] at pending
      | some nodes => exact ⟨nodes, rfl⟩
    obtain ⟨nodes, actual⟩ := initialized
    exact ufLinks_sourceLiteralTail_snapshotFrame headMemory frameRead nodeRead actual tail

private theorem ufLinks_sourceSuffixStep_snapshotFrame [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {env : Environment} {tree : HybridTree N}
    {slots : List (PrivateFrameSlot N)} {after : SourceTreeEnvironment N}
    (storage : MaintainedBackendStorage before.storage layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (run : SourceSuffixStep layout root ⟨before.storage, env, tree⟩ after) : UfLinkPayloadFrame before.storage after.storage := by
  cases run with
  | enter header nodeRead entry => exact ufLinks_sourcePendingEntry_snapshotFrame storage memory entry
  | initialized effect => exact ufLinks_sourceInitializedEffect_snapshotFrame memory effect

private theorem ufLinks_sourceSuffixRun_snapshotFrame [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {clock : HybridClock N}
    {initial : OwnedHeap} {env : Environment} {tree : HybridTree N} {after : SourceTreeEnvironment N}
    {slots : List (PrivateFrameSlot N)}
    (storage : MaintainedBackendStorage initial layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceLoopMemory layout root target successors (heapHybridInitial initial startNode clock) env tree slots)
    (different : target ≠ source) (parent : tree.parent target = some source)
    (initialFalse : TreeAncestorRun tree.parent target (some startNode) false)
    (run : Reach (SourceSuffixStep layout root) ⟨initial, env, tree⟩ after) : UfLinkPayloadFrame initial after.storage := by
  induction run with
  | refl => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | @tail before after previous step ih =>
    obtain ⟨state, stateSlots, actual, currentMemory, targetFrame, phase⟩ := sourceHybridRun_projection memory different parent initialFalse previous
    have history : SourceMaintainedHistory layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph initial state.storage := by
      simpa [actual] using sourceSuffixRun_sourceHistory storage memory different parent initialFalse previous
    have current := sourceMaintainedHistory_projection storage history
    have currentStep : SourceSuffixStep layout root ⟨state.storage, before.env, before.tree⟩ after := by simpa [actual] using step
    have first : UfLinkPayloadFrame initial state.storage := by simpa [actual] using ih
    exact ufLinkPayloadFrame_trans first (ufLinks_sourceSuffixStep_snapshotFrame current currentMemory currentStep)

private theorem ufLinks_sourceLiteralBodyRun_snapshotFrame [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {clock : HybridClock N}
    {initial : OwnedHeap} {env : Environment} {tree : HybridTree N} {after : SourceTreeEnvironment N}
    {slots : List (PrivateFrameSlot N)}
    (storage : MaintainedBackendStorage initial layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceLoopMemory layout root target successors (heapHybridInitial initial startNode clock) env tree slots)
    (different : target ≠ source) (parent : tree.parent target = some source)
    (initialFalse : TreeAncestorRun tree.parent target (some startNode) false)
    (run : Reach (SourceLiteralBodyStep layout root) ⟨initial, env, tree⟩ after) : UfLinkPayloadFrame initial after.storage :=
  ufLinks_sourceSuffixRun_snapshotFrame storage memory different parent initialFalse (sourceLiteralBodyRun_phases memory different parent initialFalse run)

end LNF.Reducible.DfsD3


/-! Complete actual insertion source probe protects snapshot payloads. Ordinary
    BEFORE Jungle/current memory constructs reachable callee/loop metadata.
    No compiled probe history, unchanged-after or idempotence input. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u
variable {N : Type u}

private theorem ufLinks_sourceVisitedStart_snapshotFrame {before after : OwnedHeap} {env next : Environment} {address : Nat}
    (live : StorageLive before)
    (run : sourceVisitedStartStatement before env address = some (after, next)) : UfLinkPayloadFrame before after := by
  cases allocate : allocateOwned before address privateVisitedRole (.set []) <;> simp [sourceVisitedStartStatement, allocate] at run
  obtain ⟨rfl, _⟩ := run
  exact ufLinkPayloadFrame_allocate live allocate

private theorem ufLinks_sourceStackStart_snapshotFrame {before after : OwnedHeap} {env next : Environment} {frameAddress stackAddress : Nat}
    (live : StorageLive before)
    (run : sourceStackStartStatement before env frameAddress stackAddress = some (after, next)) : UfLinkPayloadFrame before after := by
  cases node : env "u" <;> simp [sourceStackStartStatement, node] at run
  rename_i value
  cases frame : allocateOwned before frameAddress privateFrameRole
      (.attributes (sourcePendingEntries value) ["u", "children", "idx", "in_graph_search"]) <;> simp [frame] at run
  rename_i framed
  cases stack : allocateOwned framed stackAddress privateStackRole (.array [.reference frameAddress]) <;> simp [stack] at run
  obtain ⟨rfl, _⟩ := run
  exact ufLinkPayloadFrame_trans (ufLinkPayloadFrame_allocate live frame)
    (ufLinkPayloadFrame_allocate (allocateOwned_live live frame) stack)

private theorem ufLinks_sourceOuterStart_snapshotFrame [DecidableEq N] {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {before : OwnedHeap} {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    {after : SourceTreeEnvironment N}
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (run : SourceOuterStartRun layout root source target before env tree after) : UfLinkPayloadFrame before after.storage := by
  cases run with
  | start visit guard lca window reparent time call =>
    have first := ufLinks_sourceVisitedStart_snapshotFrame memory.live visit
    have visitedMemory := (sourceVisitedStart_projection memory visit).1
    cases window with
    | build referenceRead sourceRead targetRead allocate =>
      have second := ufLinkPayloadFrame_allocate visitedMemory.live allocate
      have windowMemory := sourceOuter_allocate visitedMemory allocate
      cases reparent with
      | run treeRead sourceRead targetRead rootRead parentField parentRead remove add =>
        have third := ufLinkPayloadFrame_private (privateStorageFrame_tree
          (initialReparent_clockFrame windowMemory.hierarchy.hierarchy.children root _ source target
            windowMemory.hierarchy.rootOwner (graphHierarchy_parentOwner windowMemory.hierarchy) windowMemory.hierarchy.levelOwner remove add))
        exact ufLinkPayloadFrame_trans first (ufLinkPayloadFrame_trans second third)

private theorem ufLinks_sourceLiteralHybridCall_snapshotFrame [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {before after : SourceTreeEnvironment N} {clock : HybridClock N}
    (storage : MaintainedBackendStorage before.storage layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceCalleeBeforeStack layout root target startNode successors before.storage before.env before.tree clock)
    (different : target ≠ source) (parent : before.tree.parent target = some source)
    (initialFalse : TreeAncestorRun before.tree.parent target (some startNode) false)
    (run : SourceLiteralHybridCallRun layout root before after) : UfLinkPayloadFrame before.storage after.storage := by
  cases run with
  | call stack body exit =>
    have first := ufLinks_sourceStackStart_snapshotFrame memory.live stack
    have current := maintainedHistory_projection storage (sourceStackStart_maintainedHistory stack)
    have stackMemory := sourceCallee_stack_projection memory stack
    exact ufLinkPayloadFrame_trans first (ufLinks_sourceLiteralBodyRun_snapshotFrame current stackMemory different parent initialFalse body)

variable {V : Type u}

private theorem ufLinks_sourceInsertionLiteral_snapshotFrame [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {after : SourceTreeEnvironment (Option V)}
    (storage : MaintainedBackendStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (run : SourceInsertionLiteralRun layout none (some x) (some y) before env tree after) : UfLinkPayloadFrame before after.storage := by
  cases run with
  | returned visit guard => exact ufLinks_sourceVisitedStart_snapshotFrame memory.live visit
  | active startup call =>
    have first := ufLinks_sourceOuterStart_snapshotFrame memory startup
    have starts := sourceOuterStart_maintainedHistory storage startup
    obtain ⟨startNode, callee, different, parent, initialFalse, forward, notOld⟩ := sourceOuterStart_jungle_projection memory parents pre post startup
    exact ufLinkPayloadFrame_trans first
      (ufLinks_sourceLiteralHybridCall_snapshotFrame (maintainedHistory_projection storage starts) callee different parent initialFalse call)

end LNF.Reducible.DfsD3

namespace LNF.Reducible.DfsD3

theorem sourceCallerInsertionDfsRun_ufLinkFrame {before after : OwnedHeap}
    {tree children intervals reverse graph pred : Nat} {source target : Int}
    (storage : CallerGraphStorage before tree children intervals reverse graph pred)
    (run : SourceCallerInsertionDfsRun tree children intervals reverse graph source target before after) :
    UfLinkPayloadFrame before after := by
  cases run with
  | @execute V instanceV J x y layout successors env hierarchy clock produced treeAddress childAddress intervalAddress reverseAddress graphAddress sourceLabel targetLabel graphReads reads parents pre post actual =>
    have initial : MaintainedBackendStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph := by
      simpa only [treeAddress,childAddress,intervalAddress,reverseAddress,graphAddress] using callerGraphStorage_successors storage
    have joint := maintainedStorage_currentJoint initial rfl graphReads
    have memory := jointBackendStorage_outerMemory joint reads
    exact ufLinks_sourceInsertionLiteral_snapshotFrame initial memory parents pre post actual

end LNF.Reducible.DfsD3
