module

public import LNF.Reducible.SourceDfsPendingEntryStorage

public section

/-! Source entry startup and complete pending Tree-mode branch. The actual
    helper guard and copied children derive the logical prefix enter step. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

inductive SourceEntryStartRun (before : OwnedHeap) (env : Environment) (mode : Bool) :
    OwnedHeap → Environment → Prop where
  | start {visited timestamp flagged : Heap} {next : Environment}
      (visit : sourceVisitedStatement before.heap env = some visited)
      (time : sourceEntryTimestamp visited env = some (timestamp, next))
      (flag : SourceModeStatementRun timestamp next mode flagged) :
      SourceEntryStartRun before env mode ⟨flagged, before.owners⟩ next

@[expose] def entryStartLoopState [DecidableEq N] (before : HeapHybridState N) (top : PrivateFrameSlot N)
    (rest : List (PrivateFrameSlot N)) (target : N) (mode : Bool) (after : OwnedHeap) : HeapHybridState N :=
  ⟨after, { hybridEntry before.control target top.frame.node with
    stack := (graphPrivateSlot top mode).frame :: rest.map (fun slot => slot.frame) }, before.buffers⟩

theorem sourceEntryStart_projection [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree : HybridTree N} {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)} {mode : Bool}
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (frameRead : env "f" = some (.reference top.address))
    (nodeRead : env "u" = some (.integer (layout.children.label top.frame.node)))
    (run : SourceEntryStartRun before.storage env mode after next) :
    SourceLoopMemory layout root target successors (entryStartLoopState before top rest target mode after)
      next tree (graphPrivateSlot top mode :: rest) ∧
      TreeAncestorRun tree.parent target (some top.frame.node) mode ∧
      next "f" = some (.reference top.address) ∧ next "u" = some (.integer (layout.children.label top.frame.node)) := by
  cases run with
  | @start visited timestamp flagged next visit time flag =>
    have visitedMemory := sourceLoopMemory_visit memory nodeRead visit
    obtain ⟨timestampMemory, locals⟩ := sourceLoopMemory_entryTimestamp visitedMemory nodeRead time
    have nextFrame := (locals "f" (by decide)).trans frameRead
    have nextNode := (locals "u" (by decide)).trans nodeRead
    obtain ⟨flaggedMemory, guard⟩ := sourceLoopMemory_mode timestampMemory nextFrame nextNode flag
    dsimp only [modeLoopState, entryClockLoopState, visitedLoopState] at flaggedMemory
    have finalMemory : SourceLoopMemory layout root target successors
        (entryStartLoopState before top rest target mode ⟨flagged, before.storage.owners⟩)
        next tree (graphPrivateSlot top mode :: rest) := by
      by_cases enabled : before.control.clock.pre top.frame.node ≥ before.control.clock.pre target <;>
        simpa [entryStartLoopState, modeLoopState, entryClockLoopState, visitedLoopState, hybridEntry, enabled] using flaggedMemory
    exact ⟨finalMemory, guard, nextFrame, nextNode⟩

inductive SourcePendingEntryRun [DecidableEq N] (layout : SourceLoopLayout N) (root node : N)
    (before : OwnedHeap) (env : Environment) (tree : HybridTree N) : OwnedHeap → Environment → HybridTree N → Prop where
  | tree {head next : Environment} {started copied : OwnedHeap} {heap : Heap} {address : Nat} {values : List Value}
      (continues : sourceLoopContinues before.heap env = some true)
      (header : sourceLoopHeader before.heap env = some head)
      (pending : sourceFramePending before.heap head = some true)
      (start : SourceEntryStartRun before head false started next)
      (copy : HeapChildCopyRun started (.reference layout.children.tree) (layout.children.label node) 1 address values copied)
      (children : sourceChildrenStatement copied.heap next (.reference address) = some heap) :
      SourcePendingEntryRun layout root node before env tree ⟨heap, copied.owners⟩ next tree
  | graph {head next : Environment} {started cleared copied : OwnedHeap} {result : HybridTree N}
      {heap : Heap} {captureAddress address : Nat} {values : List Value}
      (continues : sourceLoopContinues before.heap env = some true)
      (header : sourceLoopHeader before.heap env = some head)
      (pending : sourceFramePending before.heap head = some true)
      (start : SourceEntryStartRun before head true started next)
      (capture : ChildIteratorCapture started.heap (.reference layout.children.tree) (layout.children.label node) captureAddress)
      (clear : HeapMutableClearRun layout.children root node captureAddress 0 started tree cleared result)
      (nonRoot : graphSnapshotNonRoot cleared.heap (.reference layout.children.tree) (.integer (layout.children.label node)) = some true)
      (copy : HeapGraphCopyRun cleared next (layout.children.label node) address values copied)
      (children : sourceChildrenStatement copied.heap next (.reference address) = some heap) :
      SourcePendingEntryRun layout root node before env tree ⟨heap, copied.owners⟩ next result

theorem pendingTreeEntry_projection [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {started copied : OwnedHeap} {heap : Heap}
    {env head next : Environment} {tree : HybridTree N} {top : PrivateFrameSlot N}
    {rest : List (PrivateFrameSlot N)} {address : Nat} {values : List Value}
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (header : sourceLoopHeader before.storage.heap env = some head)
    (pending : sourceFramePending before.storage.heap head = some true)
    (start : SourceEntryStartRun before.storage head false started next)
    (copy : HeapChildCopyRun started (.reference layout.children.tree) (layout.children.label top.frame.node) 1 address values copied)
    (children : sourceChildrenStatement copied.heap next (.reference address) = some heap) :
    ∃ state slots, state.storage = (⟨heap, copied.owners⟩ : OwnedHeap) ∧
      SourceLoopMemory layout root target successors state next tree slots ∧
      HybridTreePrefixStep tree target before.control state.control ∧
      state.control = { hybridEntry before.control target top.frame.node with
        stack := enteredTreeFrame tree top.frame :: rest.map (fun slot => slot.frame) } := by
  obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
  have beforePending := sourceFramePending_true (headMemory.privateState.stack.frames top (by simp)) frameRead pending
  obtain ⟨startedMemory, guard, nextFrame, nextNode⟩ := sourceEntryStart_projection headMemory frameRead nodeRead start
  obtain ⟨copiedMemory, buffer⟩ := sourceLoopMemory_treeCopy startedMemory copy
  have afterMemory := sourceLoopMemory_children copiedMemory buffer nextFrame children
  let state : HeapHybridState N := initializedLoopState
    ⟨copied, (entryStartLoopState before top rest target false started).control, before.buffers⟩
    (graphPrivateSlot top false) rest (tree.children top.frame.node) address heap
  have controlEq : state.control = { hybridEntry before.control target top.frame.node with
      stack := enteredTreeFrame tree top.frame :: rest.map (fun slot => slot.frame) } := rfl
  have topEq : before.control.stack = top.frame :: rest.map (fun slot => slot.frame) := by
    simpa using memory.privateState.frames.symm
  have step : HybridTreePrefixStep tree target before.control state.control := by
    rw [controlEq]
    exact .enter topEq beforePending guard
  exact ⟨state, initializedPrivateSlot (graphPrivateSlot top false) (tree.children top.frame.node) address :: rest,
    rfl, afterMemory, step, controlEq⟩

end LNF.Reducible.DfsD3
