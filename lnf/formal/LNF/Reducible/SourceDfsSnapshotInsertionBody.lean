module

public import LNF.Reducible.SourceDfsSnapshotInsertionPending

public section

/-! Complete literal insertion loop preserves snapshot PAYLOADS along actual
    reachable prefixes. Current source memory is produced by existing source
    projection; generic history is used for metadata, never heap protection. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u
variable {N : Type u}

theorem sourceEncodedReparent_snapshotFrame [DecidableEq N] {layout : SourceLoopLayout N}
    {root target node child oldParent : N} {successors : N → List N}
    {before : HeapHybridState N} {after : Heap} {env : Environment} {tree : HybridTree N} {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (run : SourceEncodedReparentRun layout root node child oldParent before.storage.heap env after) :
    SnapshotPayloadFrame before.storage ⟨after, before.storage.owners⟩ := by
  cases run with
  | run treeRead nodeRead childRead rootRead parentField parentRead remove add =>
    exact snapshotPayloadFrame_private (privateStorageFrame_tree
      (initialReparent_clockFrame memory.hierarchy.hierarchy.children root oldParent node child
        memory.hierarchy.rootOwner (graphHierarchy_parentOwner memory.hierarchy) memory.hierarchy.levelOwner remove add))

theorem sourceWidenStatement_snapshotFrame {layout : SourceLoopLayout N} {root target node : N}
    {successors : N → List N} {before : HeapHybridState N} {after : Heap} {env : Environment}
    {tree : HybridTree N} {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (childRead : env "v" = some (.integer (layout.children.label node)))
    (run : sourceWidenStatement before.storage.heap env = some after) : SnapshotPayloadFrame before.storage ⟨after, before.storage.owners⟩ := by
  have actual : clockWindowWidenStatement before.storage.heap env ((loopClockLayout layout).label node) = some after := by
    simpa [sourceWidenStatement, childRead, loopClockLayout] using run
  exact snapshotPayloadFrame_role (clockWindowWiden_projection memory.clock node actual).2
    (by simp [SnapshotPayloadRegion, privateWindowRole])

theorem sourceLiteralTail_snapshotFrame [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree result : HybridTree N} {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)} {nodes : List N}
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (frameRead : env "f" = some (.reference top.address))
    (nodeRead : env "u" = some (.integer (layout.children.label top.frame.node)))
    (initialized : top.frame.children = some nodes)
    (run : SourceLiteralTailRun layout root before.storage env tree after next result) : SnapshotPayloadFrame before.storage after := by
  have topMemory := memory.privateState.stack.frames top (by simp)
  cases run with
  | finish finished exit pop =>
    have privateFrame := (sourceExitTimestamp_projection top.frame.node (rest.map (fun slot => slot.frame)) memory.clock nodeRead exit).2.2
    have first := snapshotPayloadFrame_private privateFrame
    have locals := sourceExitTimestamp_locals top.frame.node memory.clock nodeRead exit
    have currentStack := privateStack_afterFrame memory.privateState.stack privateFrame
    have second := sourcePopStatement_snapshotFrame ((locals "stack" (by decide)).trans memory.bindings.stack) currentStack.owned pop
    exact snapshotPayloadFrame_trans first second
  | skip finished select excluded => exact sourceSelectAndAdvance_snapshotFrame frameRead topMemory.owned select
  | treePush finished select mode allowed push =>
    have first := sourceSelectAndAdvance_snapshotFrame frameRead topMemory.owned select
    obtain ⟨child, selected, childRead, selectedMemory, filter, nodeFrame⟩ := sourceLoopMemory_selection memory initialized frameRead select
    exact snapshotPayloadFrame_trans first
      (sourcePushStatement_snapshotFrame selectedMemory.live selectedMemory.bindings.stack selectedMemory.privateState.stack.owned push)
  | graphPush finished select mode allowed reparent widen push =>
    have first := sourceSelectAndAdvance_snapshotFrame frameRead topMemory.owned select
    obtain ⟨child, selected, childRead, selectedMemory, filter, nodeFrame⟩ := sourceLoopMemory_selection memory initialized frameRead select
    have actualChild := by
      cases reparent with
      | run treeRead nodeRead childRead rootRead parentField parentRead remove add => exact childRead
    have second := sourceEncodedReparent_snapshotFrame selectedMemory reparent
    have reparentMemory := sourceLoopMemory_encodedReparent selectedMemory reparent
    have third := sourceWidenStatement_snapshotFrame reparentMemory actualChild widen
    have widenedMemory := sourceLoopMemory_widen reparentMemory actualChild widen
    have fourth := sourcePushStatement_snapshotFrame widenedMemory.live widenedMemory.bindings.stack widenedMemory.privateState.stack.owned push
    exact snapshotPayloadFrame_trans first (snapshotPayloadFrame_trans second (snapshotPayloadFrame_trans third fourth))

theorem sourceInitializedEffect_snapshotFrame [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree result : HybridTree N} {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (run : SourceInitializedEffectRun layout root before.storage env tree after next result) : SnapshotPayloadFrame before.storage after := by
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
    exact sourceLiteralTail_snapshotFrame headMemory frameRead nodeRead actual tail

theorem sourceSuffixStep_snapshotFrame [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {env : Environment} {tree : HybridTree N}
    {slots : List (PrivateFrameSlot N)} {after : SourceTreeEnvironment N}
    (storage : MaintainedBackendStorage before.storage layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (run : SourceSuffixStep layout root ⟨before.storage, env, tree⟩ after) : SnapshotPayloadFrame before.storage after.storage := by
  cases run with
  | enter header nodeRead entry => exact sourcePendingEntry_snapshotFrame storage memory entry
  | initialized effect => exact sourceInitializedEffect_snapshotFrame memory effect

theorem sourceSuffixRun_snapshotFrame [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {clock : HybridClock N}
    {initial : OwnedHeap} {env : Environment} {tree : HybridTree N} {after : SourceTreeEnvironment N}
    {slots : List (PrivateFrameSlot N)}
    (storage : MaintainedBackendStorage initial layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceLoopMemory layout root target successors (heapHybridInitial initial startNode clock) env tree slots)
    (different : target ≠ source) (parent : tree.parent target = some source)
    (initialFalse : TreeAncestorRun tree.parent target (some startNode) false)
    (run : Reach (SourceSuffixStep layout root) ⟨initial, env, tree⟩ after) : SnapshotPayloadFrame initial after.storage := by
  induction run with
  | refl => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | @tail before after previous step ih =>
    obtain ⟨state, stateSlots, actual, currentMemory, targetFrame, phase⟩ := sourceHybridRun_projection memory different parent initialFalse previous
    have history : SourceMaintainedHistory layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph initial state.storage := by
      simpa [actual] using sourceSuffixRun_sourceHistory storage memory different parent initialFalse previous
    have current := sourceMaintainedHistory_projection storage history
    have currentStep : SourceSuffixStep layout root ⟨state.storage, before.env, before.tree⟩ after := by simpa [actual] using step
    have first : SnapshotPayloadFrame initial state.storage := by simpa [actual] using ih
    exact snapshotPayloadFrame_trans first (sourceSuffixStep_snapshotFrame current currentMemory currentStep)

theorem sourceLiteralBodyRun_snapshotFrame [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {clock : HybridClock N}
    {initial : OwnedHeap} {env : Environment} {tree : HybridTree N} {after : SourceTreeEnvironment N}
    {slots : List (PrivateFrameSlot N)}
    (storage : MaintainedBackendStorage initial layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceLoopMemory layout root target successors (heapHybridInitial initial startNode clock) env tree slots)
    (different : target ≠ source) (parent : tree.parent target = some source)
    (initialFalse : TreeAncestorRun tree.parent target (some startNode) false)
    (run : Reach (SourceLiteralBodyStep layout root) ⟨initial, env, tree⟩ after) : SnapshotPayloadFrame initial after.storage :=
  sourceSuffixRun_snapshotFrame storage memory different parent initialFalse (sourceLiteralBodyRun_phases memory different parent initialFalse run)

end LNF.Reducible.DfsD3
