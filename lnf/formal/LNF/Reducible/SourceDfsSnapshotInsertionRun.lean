module

public import LNF.Reducible.SourceDfsSnapshotInsertionBody

public section

/-! Complete actual insertion source probe protects snapshot payloads. Ordinary
    BEFORE Jungle/current memory constructs reachable callee/loop metadata.
    No compiled probe history, unchanged-after or idempotence input. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u
variable {N : Type u}

theorem sourceVisitedStart_snapshotFrame {before after : OwnedHeap} {env next : Environment} {address : Nat}
    (live : StorageLive before)
    (run : sourceVisitedStartStatement before env address = some (after, next)) : SnapshotPayloadFrame before after := by
  cases allocate : allocateOwned before address privateVisitedRole (.set []) <;> simp [sourceVisitedStartStatement, allocate] at run
  obtain ⟨rfl, _⟩ := run
  exact snapshotPayloadFrame_allocate live allocate

theorem sourceStackStart_snapshotFrame {before after : OwnedHeap} {env next : Environment} {frameAddress stackAddress : Nat}
    (live : StorageLive before)
    (run : sourceStackStartStatement before env frameAddress stackAddress = some (after, next)) : SnapshotPayloadFrame before after := by
  cases node : env "u" <;> simp [sourceStackStartStatement, node] at run
  rename_i value
  cases frame : allocateOwned before frameAddress privateFrameRole
      (.attributes (sourcePendingEntries value) ["u", "children", "idx", "in_graph_search"]) <;> simp [frame] at run
  rename_i framed
  cases stack : allocateOwned framed stackAddress privateStackRole (.array [.reference frameAddress]) <;> simp [stack] at run
  obtain ⟨rfl, _⟩ := run
  exact snapshotPayloadFrame_trans (snapshotPayloadFrame_allocate live frame)
    (snapshotPayloadFrame_allocate (allocateOwned_live live frame) stack)

theorem sourceOuterStart_snapshotFrame [DecidableEq N] {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {before : OwnedHeap} {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    {after : SourceTreeEnvironment N}
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (run : SourceOuterStartRun layout root source target before env tree after) : SnapshotPayloadFrame before after.storage := by
  cases run with
  | start visit guard lca window reparent time call =>
    have first := sourceVisitedStart_snapshotFrame memory.live visit
    have visitedMemory := (sourceVisitedStart_projection memory visit).1
    cases window with
    | build referenceRead sourceRead targetRead allocate =>
      have second := snapshotPayloadFrame_allocate visitedMemory.live allocate
      have windowMemory := sourceOuter_allocate visitedMemory allocate
      cases reparent with
      | run treeRead sourceRead targetRead rootRead parentField parentRead remove add =>
        have third := snapshotPayloadFrame_private (privateStorageFrame_tree
          (initialReparent_clockFrame windowMemory.hierarchy.hierarchy.children root _ source target
            windowMemory.hierarchy.rootOwner (graphHierarchy_parentOwner windowMemory.hierarchy) windowMemory.hierarchy.levelOwner remove add))
        exact snapshotPayloadFrame_trans first (snapshotPayloadFrame_trans second third)

theorem sourceLiteralHybridCall_snapshotFrame [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {before after : SourceTreeEnvironment N} {clock : HybridClock N}
    (storage : MaintainedBackendStorage before.storage layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceCalleeBeforeStack layout root target startNode successors before.storage before.env before.tree clock)
    (different : target ≠ source) (parent : before.tree.parent target = some source)
    (initialFalse : TreeAncestorRun before.tree.parent target (some startNode) false)
    (run : SourceLiteralHybridCallRun layout root before after) : SnapshotPayloadFrame before.storage after.storage := by
  cases run with
  | call stack body exit =>
    have first := sourceStackStart_snapshotFrame memory.live stack
    have current := maintainedHistory_projection storage (sourceStackStart_maintainedHistory stack)
    have stackMemory := sourceCallee_stack_projection memory stack
    exact snapshotPayloadFrame_trans first (sourceLiteralBodyRun_snapshotFrame current stackMemory different parent initialFalse body)

variable {V : Type u}

theorem sourceInsertionLiteral_snapshotFrame [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {after : SourceTreeEnvironment (Option V)}
    (storage : MaintainedBackendStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (run : SourceInsertionLiteralRun layout none (some x) (some y) before env tree after) : SnapshotPayloadFrame before after.storage := by
  cases run with
  | returned visit guard => exact sourceVisitedStart_snapshotFrame memory.live visit
  | active startup call =>
    have first := sourceOuterStart_snapshotFrame memory startup
    have starts := sourceOuterStart_maintainedHistory storage startup
    obtain ⟨startNode, callee, different, parent, initialFalse, forward, notOld⟩ := sourceOuterStart_jungle_projection memory parents pre post startup
    exact snapshotPayloadFrame_trans first
      (sourceLiteralHybridCall_snapshotFrame (maintainedHistory_projection storage starts) callee different parent initialFalse call)

theorem sourceInsertionLiteral_snapshotContents [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {after : SourceTreeEnvironment (Option V)} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (storage : MaintainedBackendStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (saved : SnapshotSavedMemory before snapshot) (contents : DfsSnapshotContents before.heap snapshot data)
    (run : SourceInsertionLiteralRun layout none (some x) (some y) before env tree after) :
    DfsSnapshotContents after.storage.heap snapshot data ∧ SnapshotSavedMemory after.storage snapshot := by
  have frame := sourceInsertionLiteral_snapshotFrame storage memory parents pre post run
  exact ⟨snapshotContents_payloadFrame saved contents frame, snapshotSavedMemory_payloadFrame saved frame⟩

end LNF.Reducible.DfsD3
