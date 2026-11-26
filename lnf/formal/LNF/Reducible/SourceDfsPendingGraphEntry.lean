module

public import LNF.Reducible.SourceDfsPendingTreeEntry

public section

/-! Complete pending graph branch with actual clear/copy/store on SAME heaps.
    Root comparison is derived on the produced clear heap; reverse enumeration
    is unreachable under the current target-parent/root-None invariant. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem pendingGraphEntry_projection [DecidableEq N] {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {before : HeapHybridState N} {started cleared copied : OwnedHeap} {heap : Heap}
    {env head next : Environment} {tree result : HybridTree N} {top : PrivateFrameSlot N}
    {rest : List (PrivateFrameSlot N)} {captureAddress address : Nat} {values : List Value}
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (targetParent : tree.parent target = some source) (notSource : top.frame.node ≠ source)
    (header : sourceLoopHeader before.storage.heap env = some head)
    (pending : sourceFramePending before.storage.heap head = some true)
    (start : SourceEntryStartRun before.storage head true started next)
    (capture : ChildIteratorCapture started.heap (.reference layout.children.tree) (layout.children.label top.frame.node) captureAddress)
    (clear : HeapMutableClearRun layout.children root top.frame.node captureAddress 0 started tree cleared result)
    (copy : HeapGraphCopyRun cleared next (layout.children.label top.frame.node) address values copied)
    (children : sourceChildrenStatement copied.heap next (.reference address) = some heap) :
    ∃ state slots, state.storage = (⟨heap, copied.owners⟩ : OwnedHeap) ∧
      SourceLoopMemory layout root target successors state next result slots ∧
      GraphContinuationStep target before.control state.control ∧ TargetEdgeFrame tree result target ∧
      graphSnapshotNonRoot cleared.heap (.reference layout.children.tree) (.integer (layout.children.label top.frame.node)) = some true ∧
      state.control = { hybridEntry before.control target top.frame.node with
        stack := enteredModeFrame top.frame (successors top.frame.node) true :: rest.map (fun slot => slot.frame) } := by
  obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
  have beforePending := sourceFramePending_true (headMemory.privateState.stack.frames top (by simp)) frameRead pending
  obtain ⟨startedMemory, guard, nextFrame, nextNode⟩ := sourceEntryStart_projection headMemory frameRead nodeRead start
  have nonRoot : top.frame.node ≠ root := ancestor_true_notRoot tree.parent root target top.frame.node memory.hierarchy.rootNil
    (graphHierarchy_target_notRoot memory.hierarchy targetParent) guard
  obtain ⟨clearedMemory, targetFrame⟩ := sourceLoopMemory_clear startedMemory targetParent notSource capture clear
  have labelDifferent : layout.children.label top.frame.node ≠ layout.children.label root :=
    fun equal => nonRoot (layout.children.label_injective equal)
  have rootComparison : graphSnapshotNonRoot cleared.heap (.reference layout.children.tree)
      (.integer (layout.children.label top.frame.node)) = some true := by
    simp [graphSnapshotNonRoot, clearedMemory.rootRead, compareValues, labelDifferent]
  obtain ⟨copiedMemory, buffer⟩ := sourceLoopMemory_graphCopy clearedMemory nonRoot copy
  have afterMemory := sourceLoopMemory_children copiedMemory buffer nextFrame children
  let state : HeapHybridState N := initializedLoopState
    ⟨copied, (entryStartLoopState before top rest target true started).control, before.buffers⟩
    (graphPrivateSlot top true) rest (successors top.frame.node) address heap
  have controlEq : state.control = { hybridEntry before.control target top.frame.node with
      stack := enteredModeFrame top.frame (successors top.frame.node) true :: rest.map (fun slot => slot.frame) } := rfl
  have topEq : before.control.stack = top.frame :: rest.map (fun slot => slot.frame) := by
    simpa using memory.privateState.frames.symm
  have step : GraphContinuationStep target before.control state.control := by
    rw [controlEq]
    exact .enter topEq beforePending
  exact ⟨state, initializedPrivateSlot (graphPrivateSlot top true) (successors top.frame.node) address :: rest,
    rfl, afterMemory, step, targetFrame, rootComparison, controlEq⟩

end LNF.Reducible.DfsD3
