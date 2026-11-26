module

public import LNF.Reducible.SourceDfsInitializedPrefix

public section

/-! Actual ordinary Tree-mode actualRun phases. Logical actualRun reachability and
    first graph-entry visits are DERIVED from source actions, never supplied
    as a correct path or visited/adoption certificate. Startup remains separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u
variable {N : Type u}

structure SourceHeapEnvironment where
  storage : OwnedHeap
  env : Environment

inductive SourcePrefixStep [DecidableEq N] (layout : SourceLoopLayout N) (root : N) (tree : HybridTree N) :
    SourceHeapEnvironment → SourceHeapEnvironment → Prop where
  | enter {before : SourceHeapEnvironment} {head next : Environment} {node : N}
      {started copied : OwnedHeap} {heap : Heap} {address : Nat} {values : List Value}
      (continues : sourceLoopContinues before.storage.heap before.env = some true)
      (header : sourceLoopHeader before.storage.heap before.env = some head)
      (nodeRead : head "u" = some (.integer (layout.children.label node)))
      (pending : sourceFramePending before.storage.heap head = some true)
      (start : SourceEntryStartRun before.storage head false started next)
      (copy : HeapChildCopyRun started (.reference layout.children.tree) (layout.children.label node) 1 address values copied)
      (children : sourceChildrenStatement copied.heap next (.reference address) = some heap) :
      SourcePrefixStep layout root tree before ⟨⟨heap, copied.owners⟩, next⟩
  | initialized {before after : SourceHeapEnvironment} {head : Environment}
      (header : sourceLoopHeader before.storage.heap before.env = some head)
      (mode : sourceFrameMode before.storage.heap head = some false)
      (pending : sourceFramePending before.storage.heap head = some false)
      (run : SourceInitializedIterationRun before.storage before.env after.storage after.env) :
      SourcePrefixStep layout root tree before after

theorem sourcePrefixStep_projection [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {env : Environment} {after : SourceHeapEnvironment}
    {tree : HybridTree N} {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (run : SourcePrefixStep layout root tree ⟨before.storage, env⟩ after) :
    ∃ state resultSlots, state.storage = after.storage ∧
      SourceLoopMemory layout root target successors state after.env tree resultSlots ∧
      HybridTreePrefixStep tree target before.control state.control := by
  cases slots with
  | nil =>
    cases run with
    | enter continues header nodeRead pending start copy children =>
      simp [sourceLoopHeader, memory.bindings.stack, bindHybridTop, arrayLastRead, memory.privateState.stack.array, privateStackValues] at header
    | @initialized after head header mode pending actual =>
      simp [sourceLoopHeader, memory.bindings.stack, bindHybridTop, arrayLastRead, memory.privateState.stack.array, privateStackValues] at header
  | cons top rest =>
    cases run with
    | @enter head next node started copied heap address values continues header nodeRead pending start copy children =>
      obtain ⟨headMemory, frameRead, actualNode⟩ := sourceLoopHeader_projection memory header
      have nodeEq : node = top.frame.node := layout.children.label_injective
        (Value.integer.inj (Option.some.inj (nodeRead.symm.trans actualNode)))
      subst node
      obtain ⟨state, resultSlots, storage, afterMemory, step, control⟩ :=
        pendingTreeEntry_projection memory header pending start copy children
      exact ⟨state, resultSlots, storage, afterMemory, step⟩
    | @initialized after head header mode pending actual =>
      obtain ⟨headMemory, frameRead, actualNode⟩ := sourceLoopHeader_projection memory header
      have flag := sourceFrameMode_projection (headMemory.privateState.stack.frames top (by simp)) frameRead
      have treeMode : top.frame.graph = false := Option.some.inj (flag.symm.trans mode)
      have nodesExist : ∃ nodes, top.frame.children = some nodes := by
        cases childrenEq : top.frame.children with
        | none =>
          have frameMemory := headMemory.privateState.stack.frames top (by simp)
          have childRead : stringKeyRead before.storage.heap (.reference top.address) "children" = some .none :=
            (privateFrame_pending_iff frameMemory).mpr childrenEq
          have pendingTrue : sourceFramePending before.storage.heap head = some true := by
            simp [sourceFramePending, frameRead, childRead]
          rw [pending] at pendingTrue
          cases pendingTrue
        | some nodes => exact ⟨nodes, rfl⟩
      obtain ⟨nodes, initialized⟩ := nodesExist
      exact initializedPrefix_projection memory initialized treeMode actual

theorem sourcePrefixRun_projection [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {initial : HeapHybridState N} {env : Environment} {after : SourceHeapEnvironment}
    {tree : HybridTree N} {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors initial env tree slots)
    (run : Reach (SourcePrefixStep layout root tree) ⟨initial.storage, env⟩ after) :
    ∃ state resultSlots, state.storage = after.storage ∧
      SourceLoopMemory layout root target successors state after.env tree resultSlots ∧
      Reach (HybridTreePrefixStep tree target) initial.control state.control := by
  induction run with
  | refl => exact ⟨initial, slots, rfl, memory, .refl⟩
  | @tail middle after previous step ih =>
    obtain ⟨state, stateSlots, storage, stateMemory, logical⟩ := ih
    have middleEq : (⟨state.storage, middle.env⟩ : SourceHeapEnvironment) = middle := by rw [storage]
    rw [← middleEq] at step
    obtain ⟨nextState, nextSlots, nextStorage, nextMemory, nextLogical⟩ := sourcePrefixStep_projection stateMemory step
    exact ⟨nextState, nextSlots, nextStorage, nextMemory, .tail logical nextLogical⟩

theorem actualPrefix_firstGraph [DecidableEq N] {layout : SourceLoopLayout N} {root source target startNode : N}
    {successors : N → List N} {initial : OwnedHeap} {clock : HybridClock N} {env : Environment}
    {after : SourceHeapEnvironment} {tree : HybridTree N} {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors (heapHybridInitial initial startNode clock) env tree slots)
    (targetParent : tree.parent target = some source)
    (initialGuard : TreeAncestorRun tree.parent target (some startNode) false)
    (run : Reach (SourcePrefixStep layout root tree) ⟨initial, env⟩ after)
    {head next : Environment} {started : OwnedHeap}
    (header : sourceLoopHeader after.storage.heap after.env = some head)
    (start : SourceEntryStartRun after.storage head true started next) :
    ∃ state top rest, state.storage = after.storage ∧
      SourceLoopMemory layout root target successors state after.env tree (top :: rest) ∧
      top.frame.node = target ∧ source ∈ state.control.visited := by
  obtain ⟨state, stateSlots, storage, afterMemory, logical⟩ := sourcePrefixRun_projection memory run
  rw [← storage] at header start
  cases stateSlots with
  | nil =>
    simp [sourceLoopHeader, afterMemory.bindings.stack, bindHybridTop, arrayLastRead, afterMemory.privateState.stack.array, privateStackValues] at header
  | cons top rest =>
    obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection afterMemory header
    obtain ⟨startedMemory, guard, nextFrame, nextNode⟩ := sourceEntryStart_projection headMemory frameRead nodeRead start
    have consistent : ∀ node child, child ∈ tree.children node → tree.parent child = some node :=
      fun node child member => headMemory.hierarchy.consistent node child
        ((encodeNodes_member layout.children.label layout.children.label_injective child (tree.children node)).mpr member)
    have topEq : state.control.stack = top.frame :: rest.map (fun slot => slot.frame) := by
      simpa using headMemory.privateState.frames.symm
    obtain ⟨atTarget, beforeSource, _, _⟩ := hybridPrefix_firstGraph_target tree source target startNode
      consistent targetParent initialGuard clock state.control logical top.frame (rest.map (fun slot => slot.frame)) topEq guard
    exact ⟨state, top, rest, storage, afterMemory, atTarget, beforeSource⟩

theorem actualPrefix_graphEntryProtected [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode node : N} {successors : N → List N} {initial : OwnedHeap}
    {clock : HybridClock N} {env : Environment} {before : SourceHeapEnvironment} {tree result : HybridTree N}
    {slots : List (PrivateFrameSlot N)} {head next : Environment} {started cleared copied : OwnedHeap}
    {heap : Heap} {captureAddress address : Nat} {values : List Value}
    (memory : SourceLoopMemory layout root target successors (heapHybridInitial initial startNode clock) env tree slots)
    (different : target ≠ source) (targetParent : tree.parent target = some source)
    (initialGuard : TreeAncestorRun tree.parent target (some startNode) false)
    (actualRun : Reach (SourcePrefixStep layout root tree) ⟨initial, env⟩ before)
    (header : sourceLoopHeader before.storage.heap before.env = some head)
    (nodeRead : head "u" = some (.integer (layout.children.label node)))
    (pending : sourceFramePending before.storage.heap head = some true)
    (start : SourceEntryStartRun before.storage head true started next)
    (capture : ChildIteratorCapture started.heap (.reference layout.children.tree) (layout.children.label node) captureAddress)
    (clear : HeapMutableClearRun layout.children root node captureAddress 0 started tree cleared result)
    (copy : HeapGraphCopyRun cleared next (layout.children.label node) address values copied)
    (children : sourceChildrenStatement copied.heap next (.reference address) = some heap) :
    node = target ∧ ∃ state resultSlots, state.storage = (⟨heap, copied.owners⟩ : OwnedHeap) ∧
      SourceLoopMemory layout root target successors state next result resultSlots ∧
      ProtectedGraphControl source target state.control ∧ TargetEdgeFrame tree result target := by
  obtain ⟨state, stateSlots, storage, currentMemory, logical⟩ := sourcePrefixRun_projection memory actualRun
  rw [← storage] at header pending start
  cases stateSlots with
  | nil =>
    simp [sourceLoopHeader, currentMemory.bindings.stack, bindHybridTop, arrayLastRead, currentMemory.privateState.stack.array, privateStackValues] at header
  | cons top rest =>
    obtain ⟨headMemory, frameRead, actualNode⟩ := sourceLoopHeader_projection currentMemory header
    have nodeEq : node = top.frame.node := layout.children.label_injective
      (Value.integer.inj (Option.some.inj (nodeRead.symm.trans actualNode)))
    subst node
    obtain ⟨startedMemory, guard, nextFrame, nextNode⟩ := sourceEntryStart_projection headMemory frameRead actualNode start
    have consistent : ∀ node child, child ∈ tree.children node → tree.parent child = some node :=
      fun node child member => headMemory.hierarchy.consistent node child
        ((encodeNodes_member layout.children.label layout.children.label_injective child (tree.children node)).mpr member)
    have topEq : state.control.stack = top.frame :: rest.map (fun slot => slot.frame) := by
      simpa using headMemory.privateState.frames.symm
    obtain ⟨atTarget, beforeSource, _, _⟩ := hybridPrefix_firstGraph_target tree source target startNode
      consistent targetParent initialGuard clock state.control logical top.frame (rest.map (fun slot => slot.frame)) topEq guard
    have notSource : top.frame.node ≠ source := by rw [atTarget]; exact different
    obtain ⟨afterState, afterSlots, afterStorage, afterMemory, step, targetFrame, rootComparison, controlEq⟩ :=
      pendingGraphEntry_projection currentMemory targetParent notSource header pending start capture clear copy children
    have protectedControl : ProtectedGraphControl source target afterState.control := by
      rw [controlEq]
      exact firstGraph_controlProtected tree source target startNode different consistent targetParent initialGuard clock
        state.control logical top.frame (rest.map (fun slot => slot.frame)) topEq guard (successors top.frame.node)
    exact ⟨atTarget, afterState, afterSlots, afterStorage, afterMemory, protectedControl, targetFrame⟩

end LNF.Reducible.DfsD3
