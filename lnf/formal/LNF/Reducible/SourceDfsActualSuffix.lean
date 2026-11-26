module

public import LNF.Reducible.SourceDfsInitializedEffect

public section

/-! Actual NORMAL suffix phases. Pure Tree updates are computed by source
    operation constructors. Every next current view/control/target frame is
    derived; no desired final parent or after-memory is an execution premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u
variable {N : Type u}

structure SourceTreeEnvironment (N : Type u) where
  storage : OwnedHeap
  env : Environment
  tree : HybridTree N

inductive SourceSuffixStep [DecidableEq N] (layout : SourceLoopLayout N) (root : N) :
    SourceTreeEnvironment N → SourceTreeEnvironment N → Prop where
  | enter {before after : SourceTreeEnvironment N} {head : Environment} {node : N}
      (header : sourceLoopHeader before.storage.heap before.env = some head)
      (nodeRead : head "u" = some (.integer (layout.children.label node)))
      (run : SourcePendingEntryRun layout root node before.storage before.env before.tree after.storage after.env after.tree) :
      SourceSuffixStep layout root before after
  | initialized {before after : SourceTreeEnvironment N}
      (run : SourceInitializedEffectRun layout root before.storage before.env before.tree after.storage after.env after.tree) :
      SourceSuffixStep layout root before after

theorem sourceSuffixStep_projection [DecidableEq N] {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {before : HeapHybridState N} {env : Environment} {tree : HybridTree N}
    {after : SourceTreeEnvironment N} {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (control : ProtectedGraphControl source target before.control) (targetParent : tree.parent target = some source)
    (run : SourceSuffixStep layout root ⟨before.storage, env, tree⟩ after) :
    ∃ state resultSlots, state.storage = after.storage ∧
      SourceLoopMemory layout root target successors state after.env after.tree resultSlots ∧
      GraphContinuationStep target before.control state.control ∧
      ProtectedGraphControl source target state.control ∧ TargetEdgeFrame tree after.tree target := by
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
        have topEq : before.control.stack = top.frame :: rest.map (fun slot => slot.frame) := by
          simpa using memory.privateState.frames.symm
        cases actual with
        | tree continues actualHeader pending start copy children =>
          obtain ⟨state, resultSlots, storage, afterMemory, prefixStep, controlEq⟩ :=
            pendingTreeEntry_projection memory actualHeader pending start copy children
          have sameHead := Option.some.inj (header.symm.trans actualHeader)
          have beforePending := sourceFramePending_true (headMemory.privateState.stack.frames top (by simp)) frameRead
            (by simpa [← sameHead] using pending)
          have step : GraphContinuationStep target before.control state.control := by
            rw [controlEq]
            exact .enter topEq beforePending
          exact ⟨state, resultSlots, storage, afterMemory, step, graphControl_step control step, targetEdgeFrame_refl tree target⟩
        | graph continues actualHeader pending start capture clear nonRoot copy children =>
          have sameHead := Option.some.inj (header.symm.trans actualHeader)
          have beforePending := sourceFramePending_true (headMemory.privateState.stack.frames top (by simp)) frameRead
            (by simpa [← sameHead] using pending)
          have notSource := graphControl_pending_notSource control top.frame (by simp [topEq]) beforePending
          obtain ⟨state, resultSlots, storage, afterMemory, step, targetFrame, rootComparison, controlEq⟩ :=
            pendingGraphEntry_projection memory targetParent notSource actualHeader pending start capture clear copy children
          exact ⟨state, resultSlots, storage, afterMemory, step, graphControl_step control step, targetFrame⟩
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
        have nodesExist : ∃ nodes, top.frame.children = some nodes := by
          cases childrenEq : top.frame.children with
          | none =>
            have childRead := (privateFrame_pending_iff (headMemory.privateState.stack.frames top (by simp))).mpr childrenEq
            have pendingTrue : sourceFramePending before.storage.heap head = some true := by
              simp [sourceFramePending, frameRead, childRead]
            rw [pending] at pendingTrue
            cases pendingTrue
          | some nodes => exact ⟨nodes, rfl⟩
        obtain ⟨nodes, initialized⟩ := nodesExist
        exact sourceInitializedEffect_projection memory initialized control actual

theorem sourceSuffixRun_projection [DecidableEq N] {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {initial : HeapHybridState N} {env : Environment} {tree : HybridTree N}
    {after : SourceTreeEnvironment N} {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors initial env tree slots)
    (control : ProtectedGraphControl source target initial.control) (targetParent : tree.parent target = some source)
    (run : Reach (SourceSuffixStep layout root) ⟨initial.storage, env, tree⟩ after) :
    ∃ state resultSlots, state.storage = after.storage ∧
      SourceLoopMemory layout root target successors state after.env after.tree resultSlots ∧
      Reach (GraphContinuationStep target) initial.control state.control ∧
      ProtectedGraphControl source target state.control ∧ TargetEdgeFrame tree after.tree target := by
  induction run with
  | refl => exact ⟨initial, slots, rfl, memory, .refl, control, targetEdgeFrame_refl tree target⟩
  | @tail middle after previous step ih =>
    obtain ⟨state, stateSlots, storage, stateMemory, logical, stateControl, frame⟩ := ih
    have middleEq : (⟨state.storage, middle.env, middle.tree⟩ : SourceTreeEnvironment N) = middle := by rw [storage]
    rw [← middleEq] at step
    have currentParent := frame.1.trans targetParent
    obtain ⟨nextState, nextSlots, nextStorage, nextMemory, nextLogical, nextControl, nextFrame⟩ :=
      sourceSuffixStep_projection stateMemory stateControl currentParent step
    exact ⟨nextState, nextSlots, nextStorage, nextMemory, .tail logical nextLogical,
      nextControl, targetEdgeFrame_trans frame nextFrame⟩

theorem sourceSuffix_targetRead [DecidableEq N] {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {initial : HeapHybridState N} {env : Environment} {tree : HybridTree N}
    {after : SourceTreeEnvironment N} {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors initial env tree slots)
    (control : ProtectedGraphControl source target initial.control) (targetParent : tree.parent target = some source)
    (run : Reach (SourceSuffixStep layout root) ⟨initial.storage, env, tree⟩ after) :
    after.tree.parent target = some source ∧
      readSubscript after.storage.heap (.reference layout.parent) (.integer (layout.children.label target)) =
        some (.integer (layout.children.label source)) := by
  obtain ⟨state, stateSlots, storage, afterMemory, _, _, frame⟩ := sourceSuffixRun_projection memory control targetParent run
  have parent := frame.1.trans targetParent
  have read := afterMemory.hierarchy.hierarchy.parentReads target
  rw [storage] at read
  exact ⟨parent, by simpa [parent, sourceNodeValue] using read⟩

end LNF.Reducible.DfsD3
