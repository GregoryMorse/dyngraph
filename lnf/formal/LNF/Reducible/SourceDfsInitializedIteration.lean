module

public import LNF.Reducible.SourceDfsInitializedActions

public section

/-! Complete NORMAL iteration when the current frame is initialized. Guards,
    selected nodes and next source views are derived from actual reads/writes.
    Pending-frame entry and whole-run/startup composition remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def sourceLoopContinues (heap : Heap) (env : Environment) : Option Bool := do
  let stack ← env "stack"
  let length ← sourceArrayLength heap stack
  match length with
  | .integer size => some (decide (size ≠ 0))
  | _ => none

theorem sourceLoopContinues_nonempty {layout : SourceLoopLayout N} {root target : N} {successors : N → List N}
    {state : HeapHybridState N} {env : Environment} {tree : HybridTree N} {top : PrivateFrameSlot N}
    {rest : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors state env tree (top :: rest)) :
    sourceLoopContinues state.storage.heap env = some true := by
  simp [sourceLoopContinues, memory.bindings.stack, sourceArrayLength, memory.privateState.stack.array, privateStackValues]
  omega

inductive SourceInitializedIterationRun (before : OwnedHeap) (env : Environment) : OwnedHeap → Environment → Prop where
  | finish {head next : Environment} {timestamp heap : Heap}
      (continues : sourceLoopContinues before.heap env = some true)
      (header : sourceLoopHeader before.heap env = some head)
      (pending : sourceFramePending before.heap head = some false)
      (finished : sourceFrameFinished before.heap head = some true)
      (exit : sourceExitTimestamp before.heap head = some (timestamp, next))
      (pop : sourcePopStatement timestamp next = some heap) :
      SourceInitializedIterationRun before env ⟨heap, before.owners⟩ next
  | skip {head next : Environment} {heap : Heap}
      (continues : sourceLoopContinues before.heap env = some true)
      (header : sourceLoopHeader before.heap env = some head)
      (pending : sourceFramePending before.heap head = some false)
      (finished : sourceFrameFinished before.heap head = some false)
      (select : sourceSelectAndAdvance before.heap head = some (heap, next))
      (excluded : sourceCandidateFilter heap next = some false) :
      SourceInitializedIterationRun before env ⟨heap, before.owners⟩ next
  | treePush {head next : Environment} {heap : Heap} {address : Nat} {after : OwnedHeap}
      (continues : sourceLoopContinues before.heap env = some true)
      (header : sourceLoopHeader before.heap env = some head)
      (pending : sourceFramePending before.heap head = some false)
      (finished : sourceFrameFinished before.heap head = some false)
      (select : sourceSelectAndAdvance before.heap head = some (heap, next))
      (mode : sourceFrameMode heap next = some false)
      (allowed : sourceCandidateFilter heap next = some true)
      (push : sourcePushStatement ⟨heap, before.owners⟩ next address = some after) :
      SourceInitializedIterationRun before env after next
  | graphPush {head next : Environment} {selected reparented widened : Heap} {address : Nat} {after : OwnedHeap}
      (continues : sourceLoopContinues before.heap env = some true)
      (header : sourceLoopHeader before.heap env = some head)
      (pending : sourceFramePending before.heap head = some false)
      (finished : sourceFrameFinished before.heap head = some false)
      (select : sourceSelectAndAdvance before.heap head = some (selected, next))
      (mode : sourceFrameMode selected next = some true)
      (allowed : sourceCandidateFilter selected next = some true)
      (reparent : SourceReparentStatementRun selected next reparented)
      (widen : sourceWidenStatement reparented next = some widened)
      (push : sourcePushStatement ⟨widened, before.owners⟩ next address = some after) :
      SourceInitializedIterationRun before env after next

theorem initializedIteration_projection [DecidableEq N] {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree : HybridTree N} {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)} {nodes : List N}
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (initialized : top.frame.children = some nodes) (control : ProtectedGraphControl source target before.control)
    (run : SourceInitializedIterationRun before.storage env after next) :
    ∃ result state slots, state.storage = after ∧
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
    exact ⟨tree, finishedLoopState before top rest heap, rest, rfl, afterMemory, step,
      graphControl_step control step, targetEdgeFrame_refl tree target⟩
  | @skip head next heap continues header pending finished select excluded =>
    obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
    obtain ⟨child, selected, childRead, afterMemory, filter, nodeFrame⟩ :=
      sourceLoopMemory_selection headMemory initialized frameRead select
    have disallowed : ¬ graphCandidateAllowed before.control top.frame child :=
      of_decide_eq_false (Option.some.inj (filter.symm.trans excluded))
    have step : GraphContinuationStep target before.control (advancedHeapHybrid before top rest heap).control :=
      .skip topEq initialized selected disallowed
    exact ⟨tree, advancedHeapHybrid before top rest heap, advancedPrivateSlot top :: rest,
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
    exact ⟨tree, state, pendingPrivateSlot child address :: advancedPrivateSlot top :: rest,
      rfl, afterMemory, step, graphControl_step control step, targetEdgeFrame_refl tree target⟩
  | @graphPush head next heap reparented widened address after continues header pending finished select mode allowed reparent widen push =>
    obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
    obtain ⟨child, selected, childRead, selectedMemory, filter, nodeFrame⟩ :=
      sourceLoopMemory_selection headMemory initialized frameRead select
    have admissible : graphCandidateAllowed before.control top.frame child :=
      of_decide_eq_true (Option.some.inj (filter.symm.trans allowed))
    obtain ⟨_, _, _, _, _, _, locals⟩ := sourceSelectAndAdvance_projection headMemory.privateState initialized frameRead select
    have nextFrame : next "f" = some (.reference (advancedPrivateSlot top).address) :=
      (locals "f" (by decide)).trans frameRead
    have flag := sourceFrameMode_projection (selectedMemory.privateState.stack.frames (advancedPrivateSlot top) (by simp)) nextFrame
    have graphMode : top.frame.graph = true := Option.some.inj (flag.symm.trans mode)
    have nextNode : next "u" = some (.integer (layout.children.label top.frame.node)) := nodeFrame.trans nodeRead
    have different : target ≠ child := Ne.symm (graphControl_candidate_notProtected control top.frame child admissible).2
    obtain ⟨result, reparentMemory, targetFrame⟩ :=
      sourceLoopMemory_reparent selectedMemory nextNode childRead different reparent
    have widenedMemory := sourceLoopMemory_widen reparentMemory childRead widen
    let state : HeapHybridState N :=
      ⟨after, { (advancedHeapHybrid before top rest heap).control with
        stack := pendingFrame child :: (advancedHeapHybrid before top rest heap).control.stack
        clock := widenedHybridClock before.control.clock child }, none :: before.buffers⟩
    have afterMemory : SourceLoopMemory layout root target successors state next result
        (pendingPrivateSlot child address :: advancedPrivateSlot top :: rest) :=
      sourceLoopMemory_push widenedMemory childRead push
    have step : GraphContinuationStep target before.control state.control := by
      simpa [state, advancedHeapHybrid, graphCandidateWindow, graphMode, widenedHybridClock] using
        (GraphContinuationStep.push (target := target) topEq initialized selected admissible)
    exact ⟨result, state, pendingPrivateSlot child address :: advancedPrivateSlot top :: rest,
      rfl, afterMemory, step, graphControl_step control step, targetFrame⟩

theorem initializedIteration_targetRead [DecidableEq N] {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree : HybridTree N} {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)} {nodes : List N}
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (initialized : top.frame.children = some nodes) (control : ProtectedGraphControl source target before.control)
    (targetParent : tree.parent target = some source)
    (run : SourceInitializedIterationRun before.storage env after next) :
    readSubscript after.heap (.reference layout.parent) (.integer (layout.children.label target)) =
      some (.integer (layout.children.label source)) := by
  obtain ⟨result, state, slots, storage, afterMemory, _, _, frame⟩ := initializedIteration_projection memory initialized control run
  have parent := frame.1.trans targetParent
  have read := afterMemory.hierarchy.hierarchy.parentReads target
  rw [storage] at read
  simpa [parent, sourceNodeValue] using read

end LNF.Reducible.DfsD3
