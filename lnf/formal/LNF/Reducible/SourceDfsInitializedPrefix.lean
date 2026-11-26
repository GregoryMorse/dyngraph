module

public import LNF.Reducible.SourceDfsPendingGraphEntry

public section

/-! Tree-mode initialized source iterations refine the pre-first-graph prefix
    WITHOUT requiring targetVisited or protected-suffix control as an input. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem initializedPrefix_projection [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree : HybridTree N} {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)} {nodes : List N}
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (initialized : top.frame.children = some nodes) (treeMode : top.frame.graph = false)
    (run : SourceInitializedIterationRun before.storage env after next) :
    ∃ state slots, state.storage = after ∧
      SourceLoopMemory layout root target successors state next tree slots ∧
      HybridTreePrefixStep tree target before.control state.control := by
  have topEq : before.control.stack = top.frame :: rest.map (fun slot => slot.frame) := by
    simpa using memory.privateState.frames.symm
  cases run with
  | @finish head next timestamp heap continues header pending finished exit pop =>
    obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
    have comparison := sourceFrameFinished_projection (headMemory.privateState.stack.frames top (by simp)) initialized frameRead
    have exhausted : nodes.length ≤ top.frame.index := of_decide_eq_true (Option.some.inj (comparison.symm.trans finished))
    have afterMemory := sourceLoopMemory_finish headMemory nodeRead exit pop
    have step : HybridTreePrefixStep tree target before.control (finishedLoopState before top rest heap).control :=
      .finish topEq initialized exhausted
    exact ⟨finishedLoopState before top rest heap, rest, rfl, afterMemory, step⟩
  | @skip head next heap continues header pending finished select excluded =>
    obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
    obtain ⟨child, selected, childRead, afterMemory, filter, nodeFrame⟩ :=
      sourceLoopMemory_selection headMemory initialized frameRead select
    have disallowed : ¬ graphCandidateAllowed before.control top.frame child :=
      of_decide_eq_false (Option.some.inj (filter.symm.trans excluded))
    have excluded : ¬ (hybridOverlap before.control.clock child ∧ child ∉ before.control.visited) := by
      simpa [graphCandidateAllowed, treeMode] using disallowed
    have step : HybridTreePrefixStep tree target before.control (advancedHeapHybrid before top rest heap).control :=
      .skip topEq initialized treeMode selected excluded
    exact ⟨advancedHeapHybrid before top rest heap, advancedPrivateSlot top :: rest, rfl, afterMemory, step⟩
  | @treePush head next heap address after continues header pending finished select mode allowed push =>
    obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
    obtain ⟨child, selected, childRead, selectedMemory, filter, nodeFrame⟩ :=
      sourceLoopMemory_selection headMemory initialized frameRead select
    have admissible : graphCandidateAllowed before.control top.frame child :=
      of_decide_eq_true (Option.some.inj (filter.symm.trans allowed))
    have eligible : hybridOverlap before.control.clock child ∧ child ∉ before.control.visited := by
      simpa [graphCandidateAllowed, treeMode] using admissible
    let state : HeapHybridState N :=
      ⟨after, { (advancedHeapHybrid before top rest heap).control with
        stack := pendingFrame child :: (advancedHeapHybrid before top rest heap).control.stack }, none :: before.buffers⟩
    have afterMemory : SourceLoopMemory layout root target successors state next tree
        (pendingPrivateSlot child address :: advancedPrivateSlot top :: rest) :=
      sourceLoopMemory_push selectedMemory childRead push
    have step : HybridTreePrefixStep tree target before.control state.control :=
      .push topEq initialized treeMode selected eligible.1 eligible.2
    exact ⟨state, pendingPrivateSlot child address :: advancedPrivateSlot top :: rest, rfl, afterMemory, step⟩
  | @graphPush head next heap reparented widened address after continues header pending finished select mode allowed reparent widen push =>
    obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
    obtain ⟨child, selected, childRead, selectedMemory, filter, nodeFrame⟩ :=
      sourceLoopMemory_selection headMemory initialized frameRead select
    obtain ⟨_, _, _, _, _, _, locals⟩ := sourceSelectAndAdvance_projection headMemory.privateState initialized frameRead select
    have nextFrame : next "f" = some (.reference (advancedPrivateSlot top).address) :=
      (locals "f" (by decide)).trans frameRead
    have flag := sourceFrameMode_projection (selectedMemory.privateState.stack.frames (advancedPrivateSlot top) (by simp)) nextFrame
    have contradiction : top.frame.graph = true := Option.some.inj (flag.symm.trans mode)
    rw [treeMode] at contradiction
    cases contradiction

end LNF.Reducible.DfsD3
