module

public import LNF.Reducible.SourceDfsHybridRun

public section

/-! Literal stack=[{u:u,children:None,idx:0,in_graph_search:False}] at callee
    startup. Both fresh allocations and actual stack local binding construct
    the initial current source memory, rather than accepting it as a result. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u
variable {N : Type u}

@[expose] def sourceStackStartStatement (before : OwnedHeap) (env : Environment) (frameAddress stackAddress : Nat) :
    Option (OwnedHeap × Environment) := do
  let node ← env "u"
  let framed ← allocateOwned before frameAddress privateFrameRole
    (.attributes (sourcePendingEntries node) ["u", "children", "idx", "in_graph_search"])
  let stacked ← allocateOwned framed stackAddress privateStackRole (.array [.reference frameAddress])
  pure (stacked, bindEnvironment env "stack" (.reference stackAddress))

theorem sourceStackStart_trace {before after : OwnedHeap} {env next : Environment} {label : N → Int}
    {frameAddress stackAddress : Nat} (node : N) (nodeRead : env "u" = some (.integer (label node)))
    (run : sourceStackStartStatement before env frameAddress stackAddress = some (after, next)) :
    PrivateStackInitialRun before label node frameAddress stackAddress after ∧
      next = bindEnvironment env "stack" (.reference stackAddress) := by
  simp [sourceStackStartStatement, nodeRead] at run
  change (do
    let framed ← allocateOwned before frameAddress privateFrameRole
      (.attributes (privatePendingEntries label node) ["u", "children", "idx", "in_graph_search"])
    let stacked ← allocateOwned framed stackAddress privateStackRole (.array [.reference frameAddress])
    pure (stacked, bindEnvironment env "stack" (.reference stackAddress))) = some (after, next) at run
  cases frame : allocateOwned before frameAddress privateFrameRole
      (.attributes (privatePendingEntries label node) ["u", "children", "idx", "in_graph_search"]) with
  | none => simp [frame] at run
  | some framed =>
    cases stack : allocateOwned framed stackAddress privateStackRole (.array [.reference frameAddress]) with
    | none => simp [frame, stack] at run
    | some stacked =>
      have equal : stacked = after ∧ bindEnvironment env "stack" (.reference stackAddress) = next := by
        simpa [frame, stack] using run
      rcases equal with ⟨heapEq, envEq⟩
      subst stacked
      exact ⟨.start frame stack, envEq.symm⟩

structure SourceCalleeBeforeStack (layout : SourceLoopLayout N) (root target startNode : N)
    (successors : N → List N) (state : OwnedHeap) (env : Environment) (tree : HybridTree N)
    (clock : HybridClock N) : Prop where
  live : StorageLive state
  hierarchy : GraphHierarchy state layout.children layout.parent root tree
  clock : SourceClockMemory state env (loopClockLayout layout) layout.window clock
  graph : GraphSourceMemory state (loopGraphLayout layout) root successors
  visited : PrivateVisitedMemory state layout.children.label layout.visited []
  rootRead : readAttribute state.heap (.reference layout.children.tree) "virtual_root" = some (.integer (layout.children.label root))
  treeRef : env "dfs_tree" = some (.reference layout.children.tree)
  graphRef : env "succ" = some (.reference layout.graph)
  visitedRef : env "visited" = some (.reference layout.visited)
  targetRef : env "t" = some (.integer (layout.children.label target))
  nodeRef : env "u" = some (.integer (layout.children.label startNode))

theorem sourceCalleeBeforeStack_allocate {layout : SourceLoopLayout N} {root target startNode : N}
    {successors : N → List N} {before after : OwnedHeap} {env : Environment} {tree : HybridTree N}
    {clock : HybridClock N} {address : Nat} {role : StorageRole} {object : Object}
    (memory : SourceCalleeBeforeStack layout root target startNode successors before env tree clock)
    (run : allocateOwned before address role object = some after) :
    SourceCalleeBeforeStack layout root target startNode successors after env tree clock := by
  have privateFrame := privateStorageFrame_allocation memory.live run
  have treeFrame := ownedTreeFrame_allocation memory.live run
  exact ⟨allocateOwned_live memory.live run, graphHierarchy_afterOwnedTreeFrame memory.hierarchy treeFrame,
    ⟨clockEvent_afterAllocation memory.live memory.clock.events run,
      clockWindow_afterAllocation memory.live memory.clock.ci run, memory.clock.bindings⟩,
    graphSource_afterFrame memory.graph privateFrame, privateVisited_afterFrame memory.visited privateFrame,
    (ownedTreeFrame_attribute treeFrame memory.hierarchy.hierarchy.children.treeOwned "virtual_root").trans memory.rootRead,
    memory.treeRef, memory.graphRef, memory.visitedRef, memory.targetRef, memory.nodeRef⟩

theorem sourceCallee_stack_projection {layout : SourceLoopLayout N} {root target startNode : N}
    {successors : N → List N} {before after : OwnedHeap} {env next : Environment} {tree : HybridTree N}
    {clock : HybridClock N} {frameAddress : Nat}
    (memory : SourceCalleeBeforeStack layout root target startNode successors before env tree clock)
    (run : sourceStackStartStatement before env frameAddress layout.stack = some (after, next)) :
    SourceLoopMemory layout root target successors (heapHybridInitial after startNode clock) next tree
      [pendingPrivateSlot startNode frameAddress] := by
  obtain ⟨actual, nextEnv⟩ := sourceStackStart_trace startNode memory.nodeRef run
  obtain ⟨live, privateMemory⟩ := privateHybrid_initial layout.children.label startNode frameAddress layout.stack
    layout.visited clock memory.live memory.visited actual
  have afterStart : SourceCalleeBeforeStack layout root target startNode successors after env tree clock := by
    cases actual with
    | start frame stack => exact sourceCalleeBeforeStack_allocate (sourceCalleeBeforeStack_allocate memory frame) stack
  have clockBindings : ClockEnvironment next (loopClockLayout layout) layout.window clock := by
    rw [nextEnv]
    exact ⟨by simpa [bindEnvironment] using afterStart.clock.bindings.intervals,
      by simpa [bindEnvironment] using afterStart.clock.bindings.reverse,
      by simpa [bindEnvironment] using afterStart.clock.bindings.ci,
      by simpa [bindEnvironment] using afterStart.clock.bindings.time⟩
  have bindings : SourceLoopBindings next layout target := by
    rw [nextEnv]
    exact ⟨by simpa [bindEnvironment] using afterStart.treeRef, by simp [bindEnvironment],
      by simpa [bindEnvironment] using afterStart.visitedRef, by simpa [bindEnvironment] using afterStart.graphRef,
      by simpa [bindEnvironment] using afterStart.targetRef⟩
  exact ⟨live, afterStart.hierarchy, privateMemory,
    ⟨afterStart.clock.events, afterStart.clock.ci, clockBindings⟩, afterStart.graph, afterStart.rootRead, bindings⟩

theorem sourceCallee_normalRun_targetRead [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {before afterStack : OwnedHeap}
    {env next : Environment} {tree : HybridTree N} {clock : HybridClock N} {frameAddress : Nat}
    {after : SourceTreeEnvironment N}
    (memory : SourceCalleeBeforeStack layout root target startNode successors before env tree clock)
    (different : target ≠ source) (targetParent : tree.parent target = some source)
    (initialGuard : TreeAncestorRun tree.parent target (some startNode) false)
    (stack : sourceStackStartStatement before env frameAddress layout.stack = some (afterStack, next))
    (run : Reach (SourceSuffixStep layout root) ⟨afterStack, next, tree⟩ after) :
    after.tree.parent target = some source ∧
      readSubscript after.storage.heap (.reference layout.parent) (.integer (layout.children.label target)) =
        some (.integer (layout.children.label source)) :=
  sourceHybridRun_targetRead (sourceCallee_stack_projection memory stack) different targetParent initialGuard run

end LNF.Reducible.DfsD3
