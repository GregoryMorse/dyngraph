module

public import LNF.Reducible.SourceDfsInitializedIteration

public section

/-! Literal pending-entry visit, conditional timestamp and SAME frame's actual
    ancestor result store. Current source views and logical guard are outputs. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def sourceVisitedStatement (heap : Heap) (env : Environment) : Option Heap := do
  let visited ← env "visited"
  let node ← env "u"
  visitedInsert heap visited node

@[expose] def visitedLoopState (before : HeapHybridState N) (node : N) (after : Heap) : HeapHybridState N :=
  ⟨⟨after, before.storage.owners⟩, { before.control with visited := node :: before.control.visited }, before.buffers⟩

theorem sourceLoopMemory_visit {layout : SourceLoopLayout N} {root target : N} {successors : N → List N}
    {before : HeapHybridState N} {after : Heap} {env : Environment} {tree : HybridTree N}
    {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (nodeRead : env "u" = some (.integer (layout.children.label top.frame.node)))
    (run : sourceVisitedStatement before.storage.heap env = some after) :
    SourceLoopMemory layout root target successors (visitedLoopState before top.frame.node after) env tree (top :: rest) := by
  have insert : visitedInsert before.storage.heap (.reference layout.visited)
      (.integer (layout.children.label top.frame.node)) = some after := by
    simpa [sourceVisitedStatement, memory.bindings.visited, nodeRead] using run
  obtain ⟨values, typed, member⟩ := memory.privateState.visited.representation
  have roleFrame := visitedInsert_roleFrame typed memory.privateState.visited.owned insert
  have treeFrame := ownedTreeFrame_ofRole (by rfl) roleFrame
  have live : StorageLive ⟨after, before.storage.owners⟩ := by
    by_cases seen : Value.integer (layout.children.label top.frame.node) ∈ values
    · have same : after = before.storage.heap := by simpa [visitedInsert, typed, seen] using insert.symm
      rw [same]
      exact memory.live
    · have same : after = replaceObject before.storage.heap layout.visited
          (.set (.integer (layout.children.label top.frame.node) :: values)) := by
        simpa [visitedInsert, typed, seen] using insert.symm
      rw [same]
      exact replaceObject_storageLive _ _ memory.live
  exact ⟨live, graphHierarchy_afterOwnedTreeFrame memory.hierarchy treeFrame,
    ⟨privateStack_afterRoleFrame memory.privateState.stack roleFrame (by decide) (by decide) (by decide),
      privateVisited_insert layout.children.label_injective memory.privateState.visited top.frame.node insert,
      memory.privateState.frames, memory.privateState.buffers⟩,
    sourceClock_afterPrivateRole memory.clock 3 (by decide) roleFrame,
    graphSource_afterRoleFrame memory.graph roleFrame (by decide) (by decide),
    (ownedTreeFrame_attribute treeFrame memory.hierarchy.hierarchy.children.treeOwned "virtual_root").trans memory.rootRead,
    memory.bindings⟩

@[expose] def entryClockLoopState [DecidableEq N] (before : HeapHybridState N) (target node : N) (after : Heap) : HeapHybridState N :=
  ⟨⟨after, before.storage.owners⟩,
    { before.control with clock := (hybridEntry before.control target node).clock }, before.buffers⟩

theorem sourceLoopMemory_entryTimestamp [DecidableEq N] {layout : SourceLoopLayout N} {root target node : N}
    {successors : N → List N} {before : HeapHybridState N} {after : Heap} {env next : Environment}
    {tree : HybridTree N} {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (nodeRead : env "u" = some (.integer (layout.children.label node)))
    (run : sourceEntryTimestamp before.storage.heap env = some (after, next)) :
    SourceLoopMemory layout root target successors (entryClockLoopState before target node after) next tree slots ∧
      (∀ name, name ≠ "ts" → next name = env name) := by
  obtain ⟨clock, actual, privateFrame⟩ := sourceEntryTimestamp_projection node target memory.clock nodeRead memory.bindings.target run
  have locals := sourceEntryTimestamp_locals node target memory.clock nodeRead memory.bindings.target run
  obtain ⟨storage⟩ := memory.clock.events.storage
  obtain ⟨live, _, _⟩ := optionalTimestamp_preserves memory.live memory.hierarchy.hierarchy storage actual
  have treeFrame := optionalTimestamp_ownedTreeFrame storage actual
  have privateMemory := privateHybrid_afterFrame memory.privateState privateFrame
  exact ⟨⟨live, graphHierarchy_afterOwnedTreeFrame memory.hierarchy treeFrame,
    ⟨privateMemory.stack, privateMemory.visited, privateMemory.frames, privateMemory.buffers⟩, clock,
    graphSource_afterFrame memory.graph privateFrame,
    (ownedTreeFrame_attribute treeFrame memory.hierarchy.hierarchy.children.treeOwned "virtual_root").trans memory.rootRead,
    loopBindings_afterLocals memory.bindings (fun name _ _ _ nts => locals name nts)⟩, locals⟩

inductive SourceModeStatementRun (heap : Heap) (env : Environment) (mode : Bool) : Heap → Prop where
  | run {tree frame : Value} {node target : Int} {after : Heap}
      (treeRead : env "dfs_tree" = some tree) (frameRead : env "f" = some frame)
      (nodeRead : env "u" = some (.integer node)) (targetRead : env "t" = some (.integer target))
      (ancestor : HeapTreeAncestorRun heap tree (.integer target) (.integer node) mode)
      (store : stringKeyWrite heap frame "in_graph_search" (.boolean mode) = some after) :
      SourceModeStatementRun heap env mode after

@[expose] def modeLoopState (before : HeapHybridState N) (top : PrivateFrameSlot N) (rest : List (PrivateFrameSlot N))
    (mode : Bool) (after : Heap) : HeapHybridState N :=
  ⟨⟨after, before.storage.owners⟩,
    { before.control with stack := (graphPrivateSlot top mode).frame :: rest.map (fun slot => slot.frame) }, before.buffers⟩

theorem sourceLoopMemory_mode {layout : SourceLoopLayout N} {root target : N} {successors : N → List N}
    {before : HeapHybridState N} {after : Heap} {env : Environment} {tree : HybridTree N}
    {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)} {mode : Bool}
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (frameRead : env "f" = some (.reference top.address))
    (nodeRead : env "u" = some (.integer (layout.children.label top.frame.node)))
    (run : SourceModeStatementRun before.storage.heap env mode after) :
    SourceLoopMemory layout root target successors (modeLoopState before top rest mode after)
      env tree (graphPrivateSlot top mode :: rest) ∧
      TreeAncestorRun tree.parent target (some top.frame.node) mode := by
  cases run with
  | @run receiver frame node actualTarget after treeRead fRead uRead tRead ancestor store =>
    have treeEq := Option.some.inj (treeRead.symm.trans memory.bindings.tree)
    have frameEq := Option.some.inj (fRead.symm.trans frameRead)
    have nodeEq := Value.integer.inj (Option.some.inj (uRead.symm.trans nodeRead))
    have targetEq := Value.integer.inj (Option.some.inj (tRead.symm.trans memory.bindings.target))
    rw [treeEq, nodeEq, targetEq] at ancestor
    rw [frameEq] at store
    have topMemory := memory.privateState.stack.frames top (by simp)
    obtain ⟨entries, order, typed⟩ := topMemory.typed
    have roleFrame := stringKeyWrite_roleFrame typed topMemory.owned store
    have treeFrame := ownedTreeFrame_ofRole (by rfl) roleFrame
    have live : StorageLive ⟨after, before.storage.owners⟩ := by
      rw [stringKeyWrite_result typed store]
      exact replaceObject_storageLive _ _ memory.live
    exact ⟨⟨live, graphHierarchy_afterOwnedTreeFrame memory.hierarchy treeFrame,
      ⟨privateStack_graph mode memory.privateState.stack store,
        privateVisited_afterRoleFrame memory.privateState.visited roleFrame (by decide), rfl,
        by simpa [modeLoopState, graphPrivateSlot] using memory.privateState.buffers⟩,
      sourceClock_afterPrivateRole memory.clock 0 (by decide) roleFrame,
      graphSource_afterRoleFrame memory.graph roleFrame (by decide) (by decide),
      (ownedTreeFrame_attribute treeFrame memory.hierarchy.hierarchy.children.treeOwned "virtual_root").trans memory.rootRead,
      memory.bindings⟩,
      heapTreeAncestorRun_parent (hierarchyParentMemory memory.hierarchy.hierarchy) target (some top.frame.node) mode ancestor⟩

theorem sourceFramePending_true [DecidableEq N] {state : OwnedHeap} {env : Environment} {label : N → Int}
    {top : PrivateFrameSlot N} (memory : PrivateFrameMemory state label top)
    (frameRead : env "f" = some (.reference top.address))
    (run : sourceFramePending state.heap env = some true) : top.frame.children = none := by
  have actual : stringKeyRead state.heap (.reference top.address) "children" = some .none := by
    simp [sourceFramePending, frameRead] at run
    cases read : stringKeyRead state.heap (.reference top.address) "children" with
    | none => simp [read] at run
    | some value =>
      have equal : value = Value.none := of_decide_eq_true (by simpa [read] using run)
      simpa [equal] using read
  exact (privateFrame_pending_iff memory).mp actual

end LNF.Reducible.DfsD3
