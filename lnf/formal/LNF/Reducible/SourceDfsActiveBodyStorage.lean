module

public import LNF.Reducible.SourceDfsActivePendingStorage

public section

/-! Complete existing literal insertion body derives maintained history.
    Current private owners are extracted from metadata PRODUCED by preceding
    source steps, not supplied as after-state or compiled-history premises. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u
variable {N : Type u}

theorem sourceLiteralTail_sourceHistory [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree result : HybridTree N} {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)}
    (storage : MaintainedBackendStorage before.storage layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (frameRead : env "f" = some (.reference top.address))
    (nodeRead : env "u" = some (.integer (layout.children.label top.frame.node)))
    (run : SourceLiteralTailRun layout root before.storage env tree after next result) :
    SourceMaintainedHistory layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph before.storage after := by
  have topMemory := memory.privateState.stack.frames top (by simp)
  cases run with
  | finish finished exit pop =>
    have optional := (sourceExitTimestamp_projection top.frame.node (rest.map (fun slot => slot.frame)) memory.clock nodeRead exit).2.1
    have times := optionalTimestampRun_maintainedHistory storage optional
    exact sourceMaintainedHistory_ofPrimitives
      (maintainedBackendHistory_trans times (sourcePopStatement_maintainedHistory pop))
  | skip finished select excluded => exact sourceSelectAndAdvance_sourceHistory frameRead topMemory.owned select
  | treePush finished select mode allowed push =>
    exact sourceMaintainedHistory_trans (sourceSelectAndAdvance_sourceHistory frameRead topMemory.owned select)
      (sourceMaintainedHistory_ofPrimitives (sourcePushStatement_maintainedHistory push))
  | @graphPush next selectedHeap reparented widened address after node child oldParent finished select mode allowed reparent widen push =>
    have selected := sourceSelectAndAdvance_sourceHistory (tree := layout.children.tree)
      (children := layout.children.dictionary) (intervals := layout.intervals) (reverse := layout.reverse) (graph := layout.graph)
      frameRead topMemory.owned select
    have reparents := sourceEncodedReparent_maintainedHistory (sourceMaintainedHistory_projection storage selected) reparent
    have widens : MaintainedBackendHistory layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph
        ⟨reparented, before.storage.owners⟩ ⟨widened, before.storage.owners⟩ :=
      sourceWidenStatement_maintainedHistory widen
    exact sourceMaintainedHistory_trans selected (sourceMaintainedHistory_ofPrimitives
      (maintainedBackendHistory_trans reparents (maintainedBackendHistory_trans widens (sourcePushStatement_maintainedHistory push))))

theorem sourceInitializedEffect_sourceHistory [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree result : HybridTree N} {slots : List (PrivateFrameSlot N)}
    (storage : MaintainedBackendStorage before.storage layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (run : SourceInitializedEffectRun layout root before.storage env tree after next result) :
    SourceMaintainedHistory layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph before.storage after := by
  obtain ⟨head, continues, header, pending, tail⟩ := sourceInitializedEffect_literalTail run
  cases slots with
  | nil =>
    simp [sourceLoopHeader, memory.bindings.stack, bindHybridTop, arrayLastRead,
      memory.privateState.stack.array, privateStackValues] at header
  | cons top rest =>
    obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
    exact sourceLiteralTail_sourceHistory storage headMemory frameRead nodeRead tail

theorem sourceSuffixStep_sourceHistory [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {env : Environment} {tree : HybridTree N}
    {slots : List (PrivateFrameSlot N)} {after : SourceTreeEnvironment N}
    (storage : MaintainedBackendStorage before.storage layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (run : SourceSuffixStep layout root ⟨before.storage, env, tree⟩ after) :
    SourceMaintainedHistory layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph before.storage after.storage := by
  cases run with
  | enter header nodeRead entry => exact sourcePendingEntry_sourceHistory storage memory entry
  | initialized effect => exact sourceInitializedEffect_sourceHistory storage memory effect

theorem sourceSuffixRun_sourceHistory [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {clock : HybridClock N}
    {initial : OwnedHeap} {env : Environment} {tree : HybridTree N} {after : SourceTreeEnvironment N}
    {slots : List (PrivateFrameSlot N)}
    (storage : MaintainedBackendStorage initial layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceLoopMemory layout root target successors (heapHybridInitial initial startNode clock) env tree slots)
    (different : target ≠ source) (parent : tree.parent target = some source)
    (initialFalse : TreeAncestorRun tree.parent target (some startNode) false)
    (run : Reach (SourceSuffixStep layout root) ⟨initial, env, tree⟩ after) :
    SourceMaintainedHistory layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph initial after.storage := by
  induction run with
  | refl => exact .done _
  | @tail before after previous step ih =>
    obtain ⟨state, stateSlots, actual, currentMemory, targetFrame, phase⟩ :=
      sourceHybridRun_projection memory different parent initialFalse previous
    have history : SourceMaintainedHistory layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph initial state.storage := by
      simpa [actual] using ih
    have current := sourceMaintainedHistory_projection storage history
    have currentStep : SourceSuffixStep layout root ⟨state.storage, before.env, before.tree⟩ after := by
      simpa [actual] using step
    exact sourceMaintainedHistory_trans history (sourceSuffixStep_sourceHistory current currentMemory currentStep)

theorem sourceLiteralBodyRun_sourceHistory [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {clock : HybridClock N}
    {initial : OwnedHeap} {env : Environment} {tree : HybridTree N} {after : SourceTreeEnvironment N}
    {slots : List (PrivateFrameSlot N)}
    (storage : MaintainedBackendStorage initial layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceLoopMemory layout root target successors (heapHybridInitial initial startNode clock) env tree slots)
    (different : target ≠ source) (parent : tree.parent target = some source)
    (initialFalse : TreeAncestorRun tree.parent target (some startNode) false)
    (run : Reach (SourceLiteralBodyStep layout root) ⟨initial, env, tree⟩ after) :
    SourceMaintainedHistory layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph initial after.storage :=
  sourceSuffixRun_sourceHistory storage memory different parent initialFalse
    (sourceLiteralBodyRun_phases memory different parent initialFalse run)

end LNF.Reducible.DfsD3
