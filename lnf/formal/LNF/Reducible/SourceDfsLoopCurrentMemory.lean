module

public import LNF.Reducible.SourceDfsLoopTreeTransport

public section

/-! One current ordinary source memory, with shared labels and actual fixed
    locals. Literal header and pending-push operations produce their bindings
    and next views. This is used by the initialized normal iteration theorem. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

structure SourceLoopLayout (N : Type u) where
  children : ChildLayout N
  parent : Nat
  intervals : Nat
  reverse : Nat
  intervalCell : N → Nat
  window : Nat
  graph : Nat
  graphCell : N → Nat
  stack : Nat
  visited : Nat

@[expose] def loopClockLayout (layout : SourceLoopLayout N) : ClockLayout N :=
  ⟨layout.children.label, layout.children.label_injective, layout.intervals, layout.reverse, layout.intervalCell⟩

@[expose] def loopGraphLayout (layout : SourceLoopLayout N) : GraphSourceLayout N :=
  ⟨layout.children.label, layout.children.label_injective, layout.graph, layout.graphCell⟩

structure SourceLoopBindings (env : Environment) (layout : SourceLoopLayout N) (target : N) : Prop where
  tree : env "dfs_tree" = some (.reference layout.children.tree)
  stack : env "stack" = some (.reference layout.stack)
  visited : env "visited" = some (.reference layout.visited)
  graph : env "succ" = some (.reference layout.graph)
  target : env "t" = some (.integer (layout.children.label target))

structure SourceLoopMemory (layout : SourceLoopLayout N) (root target : N) (successors : N → List N)
    (state : HeapHybridState N) (env : Environment) (tree : HybridTree N) (slots : List (PrivateFrameSlot N)) : Prop where
  live : StorageLive state.storage
  hierarchy : GraphHierarchy state.storage layout.children layout.parent root tree
  privateState : PrivateHybridMemory layout.children.label layout.stack layout.visited slots state
  clock : SourceClockMemory state.storage env (loopClockLayout layout) layout.window state.control.clock
  graph : GraphSourceMemory state.storage (loopGraphLayout layout) root successors
  rootRead : readAttribute state.storage.heap (.reference layout.children.tree) "virtual_root" =
    some (.integer (layout.children.label root))
  bindings : SourceLoopBindings env layout target

theorem loopBindings_afterLocals {env next : Environment} {layout : SourceLoopLayout N} {target : N}
    (memory : SourceLoopBindings env layout target)
    (frame : ∀ name, name ≠ "f" → name ≠ "u" → name ≠ "v" → name ≠ "ts" → next name = env name) :
    SourceLoopBindings next layout target := by
  exact ⟨(frame "dfs_tree" (by decide) (by decide) (by decide) (by decide)).trans memory.tree,
    (frame "stack" (by decide) (by decide) (by decide) (by decide)).trans memory.stack,
    (frame "visited" (by decide) (by decide) (by decide) (by decide)).trans memory.visited,
    (frame "succ" (by decide) (by decide) (by decide) (by decide)).trans memory.graph,
    (frame "t" (by decide) (by decide) (by decide) (by decide)).trans memory.target⟩

@[expose] def sourceLoopHeader (heap : Heap) (env : Environment) : Option Environment := do
  let stack ← env "stack"
  bindHybridTop heap env stack

theorem sourceLoopHeader_projection {layout : SourceLoopLayout N} {root target : N} {successors : N → List N}
    {state : HeapHybridState N} {env next : Environment} {tree : HybridTree N} {top : PrivateFrameSlot N}
    {rest : List (PrivateFrameSlot N)} (memory : SourceLoopMemory layout root target successors state env tree (top :: rest))
    (run : sourceLoopHeader state.storage.heap env = some next) :
    SourceLoopMemory layout root target successors state next tree (top :: rest) ∧
      next "f" = some (.reference top.address) ∧ next "u" = some (.integer (layout.children.label top.frame.node)) := by
  have header : bindHybridTop state.storage.heap env (.reference layout.stack) = some next := by
    simpa [sourceLoopHeader, memory.bindings.stack] using run
  obtain ⟨frameRead, nodeRead, locals⟩ := bindHybridTop_projection memory.privateState.stack header
  refine ⟨⟨memory.live, memory.hierarchy, memory.privateState,
    ⟨memory.clock.events, memory.clock.ci, clockEnvironment_bindTop memory.clock.bindings locals⟩,
    memory.graph, memory.rootRead, loopBindings_afterLocals memory.bindings (fun name nf nu _ _ => locals name nf nu)⟩,
    frameRead, nodeRead⟩

@[expose] def sourceFramePending (heap : Heap) (env : Environment) : Option Bool := do
  let frame ← env "f"
  let children ← stringKeyRead heap frame "children"
  pure (decide (children = .none))

@[expose] def sourceFrameMode (heap : Heap) (env : Environment) : Option Bool := do
  let frame ← env "f"
  let graph ← stringKeyRead heap frame "in_graph_search"
  match graph with
  | .boolean mode => some mode
  | _ => none

theorem sourceFramePending_initialized {state : OwnedHeap} {env : Environment} {label : N → Int}
    {top : PrivateFrameSlot N} {nodes : List N} (memory : PrivateFrameMemory state label top)
    (initialized : top.frame.children = some nodes) (frameRead : env "f" = some (.reference top.address)) :
    sourceFramePending state.heap env = some false := by
  have view : PrivateBufferMemory state label (some nodes) top.buffer := initialized ▸ memory.bufferView
  obtain ⟨address, buffer, array, owned⟩ := privateBuffer_initialized view
  simp [sourceFramePending, frameRead, memory.childrenRead, buffer, privateBufferValue]

theorem sourceFrameMode_projection {state : OwnedHeap} {env : Environment} {label : N → Int}
    {top : PrivateFrameSlot N} (memory : PrivateFrameMemory state label top)
    (frameRead : env "f" = some (.reference top.address)) :
    sourceFrameMode state.heap env = some top.frame.graph := by
  simp [sourceFrameMode, frameRead, memory.graphRead]

@[expose] def sourcePendingEntries (node : Value) : String → Option Value := fun key =>
  if key = "u" then some node else
  if key = "children" then some .none else
  if key = "idx" then some (.integer 0) else
  if key = "in_graph_search" then some (.boolean false) else none

@[expose] def sourcePushStatement (before : OwnedHeap) (env : Environment) (address : Nat) : Option OwnedHeap := do
  let stack ← env "stack"
  let child ← env "v"
  let framed ← allocateOwned before address privateFrameRole
    (.attributes (sourcePendingEntries child) ["u", "children", "idx", "in_graph_search"])
  let after ← arrayAppend framed.heap stack (.reference address)
  pure ⟨after, framed.owners⟩

theorem sourcePushStatement_trace {before after : OwnedHeap} {env : Environment} {label : N → Int}
    {stackAddress frameAddress : Nat} (node : N)
    (stackRead : env "stack" = some (.reference stackAddress)) (childRead : env "v" = some (.integer (label node)))
    (run : sourcePushStatement before env frameAddress = some after) :
    PrivateStackPushRun before label node frameAddress stackAddress after := by
  simp [sourcePushStatement, stackRead, childRead] at run
  change (do
    let framed ← allocateOwned before frameAddress privateFrameRole
      (.attributes (privatePendingEntries label node) ["u", "children", "idx", "in_graph_search"])
    let heap ← arrayAppend framed.heap (.reference stackAddress) (.reference frameAddress)
    pure (OwnedHeap.mk heap framed.owners)) = some after at run
  cases allocate : allocateOwned before frameAddress privateFrameRole
      (.attributes (privatePendingEntries label node) ["u", "children", "idx", "in_graph_search"]) with
  | none => simp [allocate] at run
  | some framed =>
    cases append : arrayAppend framed.heap (.reference stackAddress) (.reference frameAddress) with
    | none => simp [allocate, append] at run
    | some heap =>
      have equal : OwnedHeap.mk heap framed.owners = after := by simpa [allocate, append] using run
      rw [← equal]
      exact .push allocate append

@[expose] def sourcePopStatement (heap : Heap) (env : Environment) : Option Heap := do
  let stack ← env "stack"
  let result ← arrayPopLast heap stack
  pure result.2

theorem sourcePopStatement_trace {heap after : Heap} {env : Environment} {stackAddress : Nat}
    (stackRead : env "stack" = some (.reference stackAddress))
    (run : sourcePopStatement heap env = some after) :
    ∃ returned, arrayPopLast heap (.reference stackAddress) = some (returned, after) := by
  simp [sourcePopStatement, stackRead] at run
  cases pop : arrayPopLast heap (.reference stackAddress) with
  | none => simp [pop] at run
  | some pair =>
    have equal : pair.2 = after := by simpa [pop] using run
    exact ⟨pair.1, by rw [← equal]⟩

theorem sourceLoopMemory_push {layout : SourceLoopLayout N} {root target node : N} {successors : N → List N}
    {before : HeapHybridState N} {after : OwnedHeap} {env : Environment} {tree : HybridTree N}
    {slots : List (PrivateFrameSlot N)} {address : Nat}
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (childRead : env "v" = some (.integer (layout.children.label node)))
    (run : sourcePushStatement before.storage env address = some after) :
    SourceLoopMemory layout root target successors
      ⟨after, { before.control with stack := pendingFrame node :: before.control.stack }, none :: before.buffers⟩
      env tree (pendingPrivateSlot node address :: slots) := by
  have push := sourcePushStatement_trace node memory.bindings.stack childRead run
  obtain ⟨live, privateMemory⟩ := privateHybrid_push node memory.live memory.privateState push
  cases push with
  | @push framed heap allocate append =>
    have allocationFrame := ownedTreeFrame_allocation memory.live allocate
    have framedHierarchy := graphHierarchy_afterOwnedTreeFrame memory.hierarchy allocationFrame
    have framedStack := privateStack_afterFrame memory.privateState.stack (privateStorageFrame_allocation memory.live allocate)
    have appendFrame := arrayAppend_roleFrame framedStack.array framedStack.owned append
    have framedGraph := graphSource_afterFrame memory.graph (privateStorageFrame_allocation memory.live allocate)
    have framedClock : SourceClockMemory framed env (loopClockLayout layout) layout.window before.control.clock :=
      ⟨clockEvent_afterAllocation memory.live memory.clock.events allocate,
        clockWindow_afterAllocation memory.live memory.clock.ci allocate, memory.clock.bindings⟩
    have afterTreeFrame := ownedTreeFrame_ofRole (by rfl) appendFrame
    exact ⟨live, graphHierarchy_afterOwnedTreeFrame framedHierarchy afterTreeFrame, privateMemory,
      sourceClock_afterPrivateRole framedClock 2 (by decide) appendFrame,
      graphSource_afterRoleFrame framedGraph appendFrame (by decide) (by decide),
      (ownedTreeFrame_attribute afterTreeFrame framedHierarchy.hierarchy.children.treeOwned "virtual_root").trans
        ((ownedTreeFrame_attribute allocationFrame memory.hierarchy.hierarchy.children.treeOwned "virtual_root").trans memory.rootRead),
      memory.bindings⟩

end LNF.Reducible.DfsD3
