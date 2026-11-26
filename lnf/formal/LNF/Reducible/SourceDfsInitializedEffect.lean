module

public import LNF.Reducible.SourceDfsEncodedReparent

public section

/-! Literal NORMAL initialized iteration with the Tree update computed from
    actual reparent arguments. Subsequent suffix steps need no result-Tree or
    correct future-memory certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

inductive SourceInitializedEffectRun [DecidableEq N] (layout : SourceLoopLayout N) (root : N)
    (before : OwnedHeap) (env : Environment) (tree : HybridTree N) : OwnedHeap → Environment → HybridTree N → Prop where
  | finish {head next : Environment} {timestamp heap : Heap}
      (continues : sourceLoopContinues before.heap env = some true)
      (header : sourceLoopHeader before.heap env = some head)
      (pending : sourceFramePending before.heap head = some false)
      (finished : sourceFrameFinished before.heap head = some true)
      (exit : sourceExitTimestamp before.heap head = some (timestamp, next))
      (pop : sourcePopStatement timestamp next = some heap) :
      SourceInitializedEffectRun layout root before env tree ⟨heap, before.owners⟩ next tree
  | skip {head next : Environment} {heap : Heap}
      (continues : sourceLoopContinues before.heap env = some true)
      (header : sourceLoopHeader before.heap env = some head)
      (pending : sourceFramePending before.heap head = some false)
      (finished : sourceFrameFinished before.heap head = some false)
      (select : sourceSelectAndAdvance before.heap head = some (heap, next))
      (excluded : sourceCandidateFilter heap next = some false) :
      SourceInitializedEffectRun layout root before env tree ⟨heap, before.owners⟩ next tree
  | treePush {head next : Environment} {heap : Heap} {address : Nat} {after : OwnedHeap}
      (continues : sourceLoopContinues before.heap env = some true)
      (header : sourceLoopHeader before.heap env = some head)
      (pending : sourceFramePending before.heap head = some false)
      (finished : sourceFrameFinished before.heap head = some false)
      (select : sourceSelectAndAdvance before.heap head = some (heap, next))
      (mode : sourceFrameMode heap next = some false)
      (allowed : sourceCandidateFilter heap next = some true)
      (push : sourcePushStatement ⟨heap, before.owners⟩ next address = some after) :
      SourceInitializedEffectRun layout root before env tree after next tree
  | graphPush {head next : Environment} {selected reparented widened : Heap} {address : Nat} {after : OwnedHeap}
      {node child oldParent : N}
      (continues : sourceLoopContinues before.heap env = some true)
      (header : sourceLoopHeader before.heap env = some head)
      (pending : sourceFramePending before.heap head = some false)
      (finished : sourceFrameFinished before.heap head = some false)
      (select : sourceSelectAndAdvance before.heap head = some (selected, next))
      (mode : sourceFrameMode selected next = some true)
      (allowed : sourceCandidateFilter selected next = some true)
      (reparent : SourceEncodedReparentRun layout root node child oldParent selected next reparented)
      (widen : sourceWidenStatement reparented next = some widened)
      (push : sourcePushStatement ⟨widened, before.owners⟩ next address = some after) :
      SourceInitializedEffectRun layout root before env tree after next (reparentedHierarchy tree root oldParent node child)

theorem sourceInitializedEffect_forget [DecidableEq N] {layout : SourceLoopLayout N} {root : N}
    {before after : OwnedHeap} {env next : Environment} {tree result : HybridTree N}
    (run : SourceInitializedEffectRun layout root before env tree after next result) :
    SourceInitializedIterationRun before env after next := by
  cases run with
  | finish continues header pending finished exit pop => exact .finish continues header pending finished exit pop
  | skip continues header pending finished select excluded => exact .skip continues header pending finished select excluded
  | treePush continues header pending finished select mode allowed push => exact .treePush continues header pending finished select mode allowed push
  | graphPush continues header pending finished select mode allowed reparent widen push =>
    exact .graphPush continues header pending finished select mode allowed (sourceEncodedReparent_forget reparent) widen push

theorem sourceInitializedEffect_projection [DecidableEq N] {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree result : HybridTree N} {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)} {nodes : List N}
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (initialized : top.frame.children = some nodes) (control : ProtectedGraphControl source target before.control)
    (run : SourceInitializedEffectRun layout root before.storage env tree after next result) :
    ∃ state slots, state.storage = after ∧
      SourceLoopMemory layout root target successors state next result slots ∧
      GraphContinuationStep target before.control state.control ∧
      ProtectedGraphControl source target state.control ∧ TargetEdgeFrame tree result target := by
  have topEq : before.control.stack = top.frame :: rest.map (fun slot => slot.frame) := by
    simpa using memory.privateState.frames.symm
  cases run with
  | @finish head next timestamp heap continues header pending finished exit pop =>
    obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
    have comparison := sourceFrameFinished_projection (headMemory.privateState.stack.frames top (by simp)) initialized frameRead
    have exhausted : nodes.length ≤ top.frame.index := of_decide_eq_true (Option.some.inj (comparison.symm.trans finished))
    have afterMemory := sourceLoopMemory_finish headMemory nodeRead exit pop
    have step : GraphContinuationStep target before.control (finishedLoopState before top rest heap).control :=
      .finish topEq initialized exhausted
    exact ⟨finishedLoopState before top rest heap, rest, rfl, afterMemory, step,
      graphControl_step control step, targetEdgeFrame_refl tree target⟩
  | @skip head next heap continues header pending finished select excluded =>
    obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
    obtain ⟨child, selected, childRead, afterMemory, filter, nodeFrame⟩ :=
      sourceLoopMemory_selection headMemory initialized frameRead select
    have disallowed : ¬ graphCandidateAllowed before.control top.frame child :=
      of_decide_eq_false (Option.some.inj (filter.symm.trans excluded))
    have step : GraphContinuationStep target before.control (advancedHeapHybrid before top rest heap).control :=
      .skip topEq initialized selected disallowed
    exact ⟨advancedHeapHybrid before top rest heap, advancedPrivateSlot top :: rest,
      rfl, afterMemory, step, graphControl_step control step, targetEdgeFrame_refl tree target⟩
  | @treePush head next heap address after continues header pending finished select mode allowed push =>
    obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
    obtain ⟨child, selected, childRead, selectedMemory, filter, nodeFrame⟩ :=
      sourceLoopMemory_selection headMemory initialized frameRead select
    have admissible : graphCandidateAllowed before.control top.frame child :=
      of_decide_eq_true (Option.some.inj (filter.symm.trans allowed))
    obtain ⟨_, _, _, _, _, _, locals⟩ := sourceSelectAndAdvance_projection headMemory.privateState initialized frameRead select
    have nextFrame : next "f" = some (.reference (advancedPrivateSlot top).address) :=
      (locals "f" (by decide)).trans frameRead
    have flag := sourceFrameMode_projection (selectedMemory.privateState.stack.frames (advancedPrivateSlot top) (by simp)) nextFrame
    have treeMode : top.frame.graph = false := Option.some.inj (flag.symm.trans mode)
    let state : HeapHybridState N :=
      ⟨after, { (advancedHeapHybrid before top rest heap).control with
        stack := pendingFrame child :: (advancedHeapHybrid before top rest heap).control.stack }, none :: before.buffers⟩
    have afterMemory : SourceLoopMemory layout root target successors state next tree
        (pendingPrivateSlot child address :: advancedPrivateSlot top :: rest) :=
      sourceLoopMemory_push selectedMemory childRead push
    have step : GraphContinuationStep target before.control state.control := by
      simpa [state, advancedHeapHybrid, graphCandidateWindow, treeMode] using
        (GraphContinuationStep.push (target := target) topEq initialized selected admissible)
    exact ⟨state, pendingPrivateSlot child address :: advancedPrivateSlot top :: rest,
      rfl, afterMemory, step, graphControl_step control step, targetEdgeFrame_refl tree target⟩
  | @graphPush head next heap reparented widened address after node encodedChild oldParent continues header pending finished select mode allowed reparent widen push =>
    obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
    obtain ⟨child, selected, childRead, selectedMemory, filter, nodeFrame⟩ :=
      sourceLoopMemory_selection headMemory initialized frameRead select
    have admissible : graphCandidateAllowed before.control top.frame child :=
      of_decide_eq_true (Option.some.inj (filter.symm.trans allowed))
    have reads : next "u" = some (.integer (layout.children.label node)) ∧
        next "v" = some (.integer (layout.children.label encodedChild)) := by
      cases reparent with
      | run treeRead uRead vRead rootRead parentField parentRead remove add => exact ⟨uRead, vRead⟩
    have nodeEq : node = top.frame.node := layout.children.label_injective
      (Value.integer.inj (Option.some.inj (reads.1.symm.trans (nodeFrame.trans nodeRead))))
    have childEq : encodedChild = child := layout.children.label_injective
      (Value.integer.inj (Option.some.inj (reads.2.symm.trans childRead)))
    subst node
    subst encodedChild
    obtain ⟨_, _, _, _, _, _, locals⟩ := sourceSelectAndAdvance_projection headMemory.privateState initialized frameRead select
    have nextFrame : next "f" = some (.reference (advancedPrivateSlot top).address) :=
      (locals "f" (by decide)).trans frameRead
    have flag := sourceFrameMode_projection (selectedMemory.privateState.stack.frames (advancedPrivateSlot top) (by simp)) nextFrame
    have graphMode : top.frame.graph = true := Option.some.inj (flag.symm.trans mode)
    have reparentMemory := sourceLoopMemory_encodedReparent selectedMemory reparent
    have widenedMemory := sourceLoopMemory_widen reparentMemory childRead widen
    let state : HeapHybridState N :=
      ⟨after, { (advancedHeapHybrid before top rest heap).control with
        stack := pendingFrame child :: (advancedHeapHybrid before top rest heap).control.stack
        clock := widenedHybridClock before.control.clock child }, none :: before.buffers⟩
    have afterMemory : SourceLoopMemory layout root target successors state next
        (reparentedHierarchy tree root oldParent top.frame.node child)
        (pendingPrivateSlot child address :: advancedPrivateSlot top :: rest) :=
      sourceLoopMemory_push widenedMemory childRead push
    have step : GraphContinuationStep target before.control state.control := by
      simpa [state, advancedHeapHybrid, graphCandidateWindow, graphMode, widenedHybridClock] using
        (GraphContinuationStep.push (target := target) topEq initialized selected admissible)
    have different : target ≠ child := Ne.symm (graphControl_candidate_notProtected control top.frame child admissible).2
    exact ⟨state, pendingPrivateSlot child address :: advancedPrivateSlot top :: rest,
      rfl, afterMemory, step, graphControl_step control step,
      reparentedHierarchy_targetFrame tree root oldParent top.frame.node child target different⟩

end LNF.Reducible.DfsD3
