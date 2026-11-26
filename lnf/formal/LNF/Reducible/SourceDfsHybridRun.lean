module

public import LNF.Reducible.SourceDfsActualSuffix

public section

/-! Whole normal phase-run induction. The pre-first-graph versus protected
    suffix alternative is derived from actual steps, not supplied as a desired
    execution split. Outer startup/constructor bindings remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u
variable {N : Type u}

theorem initializedEffect_treeMode_result [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree result : HybridTree N} {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (treeMode : top.frame.graph = false)
    (run : SourceInitializedEffectRun layout root before.storage env tree after next result) : result = tree := by
  cases run with
  | finish => rfl
  | skip => rfl
  | treePush => rfl
  | @graphPush head next selectedHeap reparented widened address after node encodedChild oldParent continues header pending finished select mode allowed reparent widen push =>
    obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
    have nodesExist : ∃ nodes, top.frame.children = some nodes := by
      cases childrenEq : top.frame.children with
      | none =>
        have childRead := (privateFrame_pending_iff (headMemory.privateState.stack.frames top (by simp))).mpr childrenEq
        have pendingTrue : sourceFramePending before.storage.heap head = some true := by simp [sourceFramePending, frameRead, childRead]
        rw [pending] at pendingTrue
        cases pendingTrue
      | some nodes => exact ⟨nodes, rfl⟩
    obtain ⟨nodes, initialized⟩ := nodesExist
    obtain ⟨child, selected, childRead, selectedMemory, filter, nodeFrame⟩ := sourceLoopMemory_selection headMemory initialized frameRead select
    obtain ⟨_, _, _, _, _, _, locals⟩ := sourceSelectAndAdvance_projection headMemory.privateState initialized frameRead select
    have nextFrame := (locals "f" (by decide)).trans frameRead
    have flag := sourceFrameMode_projection (selectedMemory.privateState.stack.frames (advancedPrivateSlot top) (by simp)) nextFrame
    have contradiction : top.frame.graph = true := Option.some.inj (flag.symm.trans mode)
    rw [treeMode] at contradiction
    cases contradiction

theorem sourceSuffixStep_fromPrefix [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {clock : HybridClock N}
    {before : HeapHybridState N} {env : Environment} {tree : HybridTree N}
    {after : SourceTreeEnvironment N} {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (different : target ≠ source) (targetParent : tree.parent target = some source)
    (initialGuard : TreeAncestorRun tree.parent target (some startNode) false)
    (logical : Reach (HybridTreePrefixStep tree target) (hybridInitial startNode clock) before.control)
    (run : SourceSuffixStep layout root ⟨before.storage, env, tree⟩ after) :
    ∃ state resultSlots, state.storage = after.storage ∧
      SourceLoopMemory layout root target successors state after.env after.tree resultSlots ∧
      TargetEdgeFrame tree after.tree target ∧
      ((after.tree = tree ∧ Reach (HybridTreePrefixStep tree target) (hybridInitial startNode clock) state.control) ∨
        ProtectedGraphControl source target state.control) := by
  have consistent : ∀ node child, child ∈ tree.children node → tree.parent child = some node :=
    fun node child member => memory.hierarchy.consistent node child
      ((encodeNodes_member layout.children.label layout.children.label_injective child (tree.children node)).mpr member)
  have invariant := hybridPrefix_run tree target startNode consistent clock before.control logical
  cases after with
  | mk afterStorage afterEnv afterTree =>
    cases run with
    | @enter head node header nodeRead actual =>
      cases slots with
      | nil =>
        simp [sourceLoopHeader, memory.bindings.stack, bindHybridTop, arrayLastRead, memory.privateState.stack.array, privateStackValues] at header
      | cons top rest =>
        obtain ⟨headMemory, frameRead, actualNode⟩ := sourceLoopHeader_projection memory header
        have nodeEq : node = top.frame.node := layout.children.label_injective
          (Value.integer.inj (Option.some.inj (nodeRead.symm.trans actualNode)))
        subst node
        have topEq : before.control.stack = top.frame :: rest.map (fun slot => slot.frame) := by simpa using memory.privateState.frames.symm
        cases actual with
        | tree continues actualHeader pending start copy children =>
          obtain ⟨state, resultSlots, storage, afterMemory, step, controlEq⟩ :=
            pendingTreeEntry_projection memory actualHeader pending start copy children
          exact ⟨state, resultSlots, storage, afterMemory, targetEdgeFrame_refl tree target, Or.inl ⟨rfl, .tail logical step⟩⟩
        | graph continues actualHeader pending start capture clear nonRoot copy children =>
          obtain ⟨currentMemory, currentFrame, currentNode⟩ := sourceLoopHeader_projection memory actualHeader
          obtain ⟨startedMemory, guard, nextFrame, nextNode⟩ := sourceEntryStart_projection currentMemory currentFrame currentNode start
          obtain ⟨atTarget, beforeSource, _, _⟩ := hybridPrefix_firstGraph_target tree source target startNode
            consistent targetParent initialGuard clock before.control logical top.frame (rest.map (fun slot => slot.frame)) topEq guard
          have notSource : top.frame.node ≠ source := by rw [atTarget]; exact different
          obtain ⟨state, resultSlots, storage, afterMemory, step, targetFrame, rootComparison, controlEq⟩ :=
            pendingGraphEntry_projection memory targetParent notSource actualHeader pending start capture clear copy children
          have protectedControl : ProtectedGraphControl source target state.control := by
            rw [controlEq]
            exact firstGraph_controlProtected tree source target startNode different consistent targetParent initialGuard clock
              before.control logical top.frame (rest.map (fun slot => slot.frame)) topEq guard (successors top.frame.node)
          exact ⟨state, resultSlots, storage, afterMemory, targetFrame, Or.inr protectedControl⟩
    | initialized actual =>
      have headerExists : ∃ head, sourceLoopHeader before.storage.heap env = some head ∧
          sourceFramePending before.storage.heap head = some false := by
        cases actual with
        | finish continues header pending finished exit pop => exact ⟨_, header, pending⟩
        | skip continues header pending finished select excluded => exact ⟨_, header, pending⟩
        | treePush continues header pending finished select mode allowed push => exact ⟨_, header, pending⟩
        | graphPush continues header pending finished select mode allowed reparent widen push => exact ⟨_, header, pending⟩
      obtain ⟨head, header, pending⟩ := headerExists
      cases slots with
      | nil =>
        simp [sourceLoopHeader, memory.bindings.stack, bindHybridTop, arrayLastRead, memory.privateState.stack.array, privateStackValues] at header
      | cons top rest =>
        obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
        have member : top.frame ∈ before.control.stack := by rw [← memory.privateState.frames]; simp
        have treeMode := invariant.graphFalse top.frame member
        have nodesExist : ∃ nodes, top.frame.children = some nodes := by
          cases childrenEq : top.frame.children with
          | none =>
            have childRead := (privateFrame_pending_iff (headMemory.privateState.stack.frames top (by simp))).mpr childrenEq
            have pendingTrue : sourceFramePending before.storage.heap head = some true := by simp [sourceFramePending, frameRead, childRead]
            rw [pending] at pendingTrue
            cases pendingTrue
          | some nodes => exact ⟨nodes, rfl⟩
        obtain ⟨nodes, initialized⟩ := nodesExist
        have resultEq := initializedEffect_treeMode_result memory treeMode actual
        change afterTree = tree at resultEq
        subst afterTree
        obtain ⟨state, resultSlots, storage, afterMemory, step⟩ :=
          initializedPrefix_projection memory initialized treeMode (sourceInitializedEffect_forget actual)
        exact ⟨state, resultSlots, storage, afterMemory, targetEdgeFrame_refl tree target, Or.inl ⟨rfl, .tail logical step⟩⟩

theorem sourceHybridRun_projection [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {clock : HybridClock N}
    {initial : OwnedHeap} {env : Environment} {tree : HybridTree N} {after : SourceTreeEnvironment N}
    {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors (heapHybridInitial initial startNode clock) env tree slots)
    (different : target ≠ source) (targetParent : tree.parent target = some source)
    (initialGuard : TreeAncestorRun tree.parent target (some startNode) false)
    (run : Reach (SourceSuffixStep layout root) ⟨initial, env, tree⟩ after) :
    ∃ state resultSlots, state.storage = after.storage ∧
      SourceLoopMemory layout root target successors state after.env after.tree resultSlots ∧
      TargetEdgeFrame tree after.tree target ∧
      ((after.tree = tree ∧ Reach (HybridTreePrefixStep tree target) (hybridInitial startNode clock) state.control) ∨
        ProtectedGraphControl source target state.control) := by
  induction run with
  | refl => exact ⟨heapHybridInitial initial startNode clock, slots, rfl, memory, targetEdgeFrame_refl tree target, Or.inl ⟨rfl, .refl⟩⟩
  | @tail middle after previous step ih =>
    obtain ⟨state, stateSlots, storage, stateMemory, targetFrame, phase⟩ := ih
    have middleEq : (⟨state.storage, middle.env, middle.tree⟩ : SourceTreeEnvironment N) = middle := by rw [storage]
    rw [← middleEq] at step
    rcases phase with prefixCase | protectedControl
    · rcases prefixCase with ⟨treeEq, logical⟩
      rw [treeEq] at stateMemory step
      obtain ⟨nextState, nextSlots, nextStorage, nextMemory, nextFrame, nextPhase⟩ :=
        sourceSuffixStep_fromPrefix stateMemory different targetParent initialGuard logical step
      exact ⟨nextState, nextSlots, nextStorage, nextMemory, nextFrame, nextPhase⟩
    · obtain ⟨nextState, nextSlots, nextStorage, nextMemory, nextLogical, nextControl, nextFrame⟩ :=
        sourceSuffixStep_projection stateMemory protectedControl (targetFrame.1.trans targetParent) step
      exact ⟨nextState, nextSlots, nextStorage, nextMemory, targetEdgeFrame_trans targetFrame nextFrame, Or.inr nextControl⟩

theorem sourceHybridRun_targetRead [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {clock : HybridClock N}
    {initial : OwnedHeap} {env : Environment} {tree : HybridTree N} {after : SourceTreeEnvironment N}
    {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors (heapHybridInitial initial startNode clock) env tree slots)
    (different : target ≠ source) (targetParent : tree.parent target = some source)
    (initialGuard : TreeAncestorRun tree.parent target (some startNode) false)
    (run : Reach (SourceSuffixStep layout root) ⟨initial, env, tree⟩ after) :
    after.tree.parent target = some source ∧
      readSubscript after.storage.heap (.reference layout.parent) (.integer (layout.children.label target)) =
        some (.integer (layout.children.label source)) := by
  obtain ⟨state, resultSlots, storage, afterMemory, frame, phase⟩ := sourceHybridRun_projection memory different targetParent initialGuard run
  have parent := frame.1.trans targetParent
  have read := afterMemory.hierarchy.hierarchy.parentReads target
  rw [storage] at read
  exact ⟨parent, by simpa [parent, sourceNodeValue] using read⟩

end LNF.Reducible.DfsD3
