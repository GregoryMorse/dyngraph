module

public import LNF.Reducible.SourceDfsNormalBody

public section

/-! Derive the extra pure observations used by phase semantics from actual
    pending-entry writes. They are conclusions on the produced heap/environment,
    never correct-after-header, initialized-frame or stack-shape premises. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem bindEnvironment_sameRead {env : Environment} {name : String} {value : Value}
    (read : env name = some value) : bindEnvironment env name value = env := by
  funext current
  by_cases same : current = name
  · simp [bindEnvironment, same, read]
  · simp [bindEnvironment, same]

theorem sourceLoopHeader_same [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {state : HeapHybridState N} {env : Environment} {tree : HybridTree N}
    {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors state env tree (top :: rest))
    (frameRead : env "f" = some (.reference top.address))
    (nodeRead : env "u" = some (.integer (layout.children.label top.frame.node))) :
    sourceLoopHeader state.storage.heap env = some env := by
  have frame := memory.privateState.stack.frames top (by simp)
  simp [sourceLoopHeader, memory.bindings.stack, bindHybridTop,
    privateStack_topRead memory.privateState.stack, frame.nodeRead,
    bindEnvironment_sameRead frameRead, bindEnvironment_sameRead nodeRead]

theorem sourceInitialized_pureObservations [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {state : HeapHybridState N} {env : Environment} {tree : HybridTree N}
    {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)} {nodes : List N}
    (memory : SourceLoopMemory layout root target successors state env tree (top :: rest))
    (frameRead : env "f" = some (.reference top.address))
    (nodeRead : env "u" = some (.integer (layout.children.label top.frame.node)))
    (initialized : top.frame.children = some nodes) :
    sourceLoopContinues state.storage.heap env = some true ∧
      sourceLoopHeader state.storage.heap env = some env ∧ sourceFramePending state.storage.heap env = some false :=
  ⟨sourceLoopContinues_nonempty memory, sourceLoopHeader_same memory frameRead nodeRead,
    sourceFramePending_initialized (memory.privateState.stack.frames top (by simp)) initialized frameRead⟩

theorem sourcePendingEntry_pureObservations [DecidableEq N] {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree result : HybridTree N} {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (targetParent : tree.parent target = some source)
    (graphSafe : TreeAncestorRun tree.parent target (some top.frame.node) true → top.frame.node ≠ source)
    (run : SourcePendingEntryRun layout root top.frame.node before.storage env tree after next result) :
    sourceLoopContinues after.heap next = some true ∧
      sourceLoopHeader after.heap next = some next ∧ sourceFramePending after.heap next = some false := by
  cases run with
  | tree continues header pending start copy children =>
    obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
    obtain ⟨startedMemory, guard, nextFrame, nextNode⟩ := sourceEntryStart_projection headMemory frameRead nodeRead start
    obtain ⟨copiedMemory, buffer⟩ := sourceLoopMemory_treeCopy startedMemory copy
    have currentMemory := sourceLoopMemory_children copiedMemory buffer nextFrame children
    exact sourceInitialized_pureObservations currentMemory nextFrame nextNode rfl
  | graph continues header pending start capture clear nonRoot copy children =>
    obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
    obtain ⟨startedMemory, guard, nextFrame, nextNode⟩ := sourceEntryStart_projection headMemory frameRead nodeRead start
    have nodeNotRoot := ancestor_true_notRoot tree.parent root target top.frame.node memory.hierarchy.rootNil
      (graphHierarchy_target_notRoot memory.hierarchy targetParent) guard
    obtain ⟨clearedMemory, targetFrame⟩ := sourceLoopMemory_clear startedMemory targetParent (graphSafe guard) capture clear
    obtain ⟨copiedMemory, buffer⟩ := sourceLoopMemory_graphCopy clearedMemory nodeNotRoot copy
    have currentMemory := sourceLoopMemory_children copiedMemory buffer nextFrame children
    exact sourceInitialized_pureObservations currentMemory nextFrame nextNode rfl

theorem sourcePendingEntry_pending [DecidableEq N] {layout : SourceLoopLayout N} {root node : N}
    {before after : OwnedHeap} {env next : Environment} {tree result : HybridTree N}
    (run : SourcePendingEntryRun layout root node before env tree after next result) :
    ∃ head, sourceLoopHeader before.heap env = some head ∧ sourceFramePending before.heap head = some true := by
  cases run with
  | tree continues header pending start copy children => exact ⟨_, header, pending⟩
  | graph continues header pending start capture clear nonRoot copy children => exact ⟨_, header, pending⟩

end LNF.Reducible.DfsD3
