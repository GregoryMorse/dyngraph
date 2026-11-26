module

public import LNF.Reducible.SourceDfsLoopCurrentMemory

public section

/-! Same actual heaps through initialized-loop selection, complete normal
    reparent writes, window widening and exit/pop. All next views are produced
    here; source iteration accepts only literal normal operation traces. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem sourceLoopMemory_selection [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {after : Heap} {env next : Environment}
    {tree : HybridTree N} {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)} {nodes : List N}
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (initialized : top.frame.children = some nodes) (frameRead : env "f" = some (.reference top.address))
    (run : sourceSelectAndAdvance before.storage.heap env = some (after, next)) :
    ∃ node, nodes[top.frame.index]? = some node ∧ next "v" = some (.integer (layout.children.label node)) ∧
      SourceLoopMemory layout root target successors (advancedHeapHybrid before top rest after)
        next tree (advancedPrivateSlot top :: rest) ∧
      sourceCandidateFilter after next = some (decide (graphCandidateAllowed before.control top.frame node)) ∧
      next "u" = env "u" := by
  obtain ⟨node, selected, nextEnv, increment, roleFrame, privateMemory, locals⟩ :=
    sourceSelectAndAdvance_projection memory.privateState initialized frameRead run
  have topMemory := memory.privateState.stack.frames top (by simp)
  have write : stringKeyWrite before.storage.heap (.reference top.address) "idx"
      (.integer (top.frame.index + 1)) = some after := by
    simpa [privateFrameAdvanceHeap, topMemory.indexRead] using increment
  obtain ⟨entries, order, typed⟩ := topMemory.typed
  have live : StorageLive ⟨after, before.storage.owners⟩ := by
    rw [stringKeyWrite_result typed write]
    exact replaceObject_storageLive _ _ memory.live
  have nextClock : SourceClockMemory ⟨after, before.storage.owners⟩ next (loopClockLayout layout)
      layout.window before.control.clock := by
    have old := sourceClock_afterPrivateRole memory.clock 0 (by decide) roleFrame
    exact ⟨old.events, old.ci,
      ⟨(locals "dfs_int" (by decide)).trans memory.clock.bindings.intervals,
        (locals "dfs_revint" (by decide)).trans memory.clock.bindings.reverse,
        (locals "ci" (by decide)).trans memory.clock.bindings.ci,
        (locals "ts" (by decide)).trans memory.clock.bindings.time⟩⟩
  have nextFrame : next "f" = some (.reference (advancedPrivateSlot top).address) :=
    (locals "f" (by decide)).trans frameRead
  have nextChild : next "v" = some (.integer (layout.children.label node)) := by simp [nextEnv, bindEnvironment]
  have nextVisited := (locals "visited" (by decide)).trans memory.bindings.visited
  have filter := sourceCandidateFilter_projection (before := advancedHeapHybrid before top rest after) (layout := loopClockLayout layout) nextClock privateMemory node nextFrame nextChild nextVisited
  change sourceCandidateFilter after next = some (decide (graphCandidateAllowed before.control top.frame node)) at filter
  have treeFrame := ownedTreeFrame_ofRole (by rfl) roleFrame
  exact ⟨node, selected, nextChild,
    ⟨live, graphHierarchy_afterOwnedTreeFrame memory.hierarchy treeFrame, privateMemory, nextClock,
      graphSource_afterRoleFrame memory.graph roleFrame (by decide) (by decide),
      (ownedTreeFrame_attribute treeFrame memory.hierarchy.hierarchy.children.treeOwned "virtual_root").trans memory.rootRead,
      loopBindings_afterLocals memory.bindings (fun name _ _ nv _ => locals name nv)⟩,
    filter, locals "u" (by decide)⟩

inductive SourceReparentStatementRun (heap : Heap) (env : Environment) : Heap → Prop where
  | run {tree dictionary : Value} {node child parent root : Int} {middle after : Heap}
      (treeRead : env "dfs_tree" = some tree)
      (nodeRead : env "u" = some (.integer node)) (childRead : env "v" = some (.integer child))
      (rootRead : readAttribute heap tree "virtual_root" = some (.integer root))
      (parentField : readAttribute heap tree "pred" = some dictionary)
      (parentRead : readSubscript heap dictionary (.integer child) = some (.integer parent))
      (remove : TreeRemoveWriteRun heap tree parent child root middle)
      (add : TreeAddWriteRun middle tree node child root after) : SourceReparentStatementRun heap env after

theorem sourceLoopMemory_reparent [DecidableEq N] {layout : SourceLoopLayout N} {root target node child : N}
    {successors : N → List N} {before : HeapHybridState N} {after : Heap} {env : Environment}
    {tree : HybridTree N} {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (nodeRead : env "u" = some (.integer (layout.children.label node)))
    (childRead : env "v" = some (.integer (layout.children.label child))) (different : target ≠ child)
    (run : SourceReparentStatementRun before.storage.heap env after) :
    ∃ result, SourceLoopMemory layout root target successors
        ⟨⟨after, before.storage.owners⟩, before.control, before.buffers⟩ env result slots ∧
      TargetEdgeFrame tree result target := by
  cases run with
  | @run receiver dictionary actualNode actualChild actualParent actualRoot middle after treeRead uRead vRead rootRead parentField parentRead remove add =>
    have receiverEq := Option.some.inj (treeRead.symm.trans memory.bindings.tree)
    have nodeEq := Value.integer.inj (Option.some.inj (uRead.symm.trans nodeRead))
    have childEq := Value.integer.inj (Option.some.inj (vRead.symm.trans childRead))
    rw [receiverEq] at rootRead parentField remove add
    have rootEq := Value.integer.inj (Option.some.inj (rootRead.symm.trans memory.rootRead))
    have dictionaryEq := Option.some.inj (parentField.symm.trans memory.hierarchy.hierarchy.parentField)
    rw [dictionaryEq, childEq] at parentRead
    have beforeParent := memory.hierarchy.hierarchy.parentReads child
    cases logicalParent : tree.parent child with
    | none =>
      simp [logicalParent, sourceNodeValue] at beforeParent
      rw [beforeParent] at parentRead
      cases parentRead
    | some oldParent =>
      have parentEq : actualParent = layout.children.label oldParent := by
        have read : readSubscript before.storage.heap (.reference layout.parent) (.integer (layout.children.label child)) =
            some (.integer (layout.children.label oldParent)) := by simpa [logicalParent, sourceNodeValue] using beforeParent
        exact Value.integer.inj (Option.some.inj (parentRead.symm.trans read))
      rw [parentEq, childEq, rootEq] at remove
      rw [nodeEq, childEq, rootEq] at add
      have actual : HeapReparentRun before.storage.heap layout.children layout.parent root node child after :=
        .reparent (by simpa [parentEq] using parentRead) remove add
      obtain ⟨result, live, hierarchy, targetFrame, clockFrame⟩ :=
        heapReparent_otherTarget memory.live memory.hierarchy different actual
      have privateFrame := privateStorageFrame_tree clockFrame
      have rootFrame := (treeAddWrite_attribute_frame "virtual_root" add).trans
        (treeRemoveWrite_attribute_frame "virtual_root" remove)
      exact ⟨result, ⟨live, hierarchy, privateHybrid_afterFrame memory.privateState privateFrame,
        sourceClock_afterTreeFrame memory.clock clockFrame, graphSource_afterFrame memory.graph privateFrame,
        rootFrame.trans memory.rootRead, memory.bindings⟩, targetFrame⟩

@[expose] def sourceWidenStatement (heap : Heap) (env : Environment) : Option Heap := do
  let child ← env "v"
  match child with
  | .integer node => clockWindowWidenStatement heap env node
  | _ => none

theorem sourceLoopMemory_widen [DecidableEq N] {layout : SourceLoopLayout N} {root target node : N}
    {successors : N → List N} {before : HeapHybridState N} {after : Heap} {env : Environment}
    {tree : HybridTree N} {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (childRead : env "v" = some (.integer (layout.children.label node)))
    (run : sourceWidenStatement before.storage.heap env = some after) :
    SourceLoopMemory layout root target successors
      ⟨⟨after, before.storage.owners⟩, { before.control with clock := widenedHybridClock before.control.clock node }, before.buffers⟩
      env tree slots := by
  have actual : clockWindowWidenStatement before.storage.heap env ((loopClockLayout layout).label node) = some after := by
    simpa [sourceWidenStatement, childRead, loopClockLayout] using run
  obtain ⟨clock, roleFrame⟩ := clockWindowWiden_projection memory.clock node actual
  have high := (clockWindow_slotReads memory.clock.ci).2
  have post := (clockEvent_slotRead memory.clock.events node).2
  have store : arraySet before.storage.heap (.reference layout.window) 1
      (.integer ((max before.control.clock.windowHigh (before.control.clock.post node) : Nat) : Int)) = some after := by
    simpa [clockWindowWidenStatement, memory.clock.bindings.ci, high, memory.clock.bindings.intervals, post, integer_max_naturals] using actual
  have privateMemory := privateHybrid_afterWindow memory.privateState roleFrame
  have treeFrame := ownedTreeFrame_ofRole (by rfl) roleFrame
  exact ⟨arrayMutation_storageLive memory.live (arraySet_mutation store),
    graphHierarchy_afterOwnedTreeFrame memory.hierarchy treeFrame,
    ⟨privateMemory.stack, privateMemory.visited, privateMemory.frames, privateMemory.buffers⟩, clock,
    graphSource_afterRoleFrame memory.graph roleFrame (by decide) (by decide),
    (ownedTreeFrame_attribute treeFrame memory.hierarchy.hierarchy.children.treeOwned "virtual_root").trans memory.rootRead,
    memory.bindings⟩

theorem optionalTimestamp_ownedTreeFrame {before after : OwnedHeap} {intervals reverse : Value}
    {node time : Int} {index : Nat} {enabled : Prop}
    (storage : TimestampStorage before.owners before.heap intervals reverse)
    (run : OptionalTimestampRun intervals reverse node index time enabled before after) :
    OwnedTreeFrame before after := by
  cases run with
  | skip disabled => intro address role owned tree; exact ⟨rfl, rfl⟩
  | write enabled actual => exact ownedTreeFrame_ofHeapFrame (timestampHeapRun_tree_frame storage actual)

@[expose] def finishedLoopState [DecidableEq N] (before : HeapHybridState N) (top : PrivateFrameSlot N)
    (rest : List (PrivateFrameSlot N)) (after : Heap) : HeapHybridState N :=
  ⟨⟨after, before.storage.owners⟩, hybridExit before.control top.frame.node (rest.map (fun slot => slot.frame)),
    rest.map (fun slot => slot.buffer)⟩

theorem sourceLoopMemory_finish [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {timestamp after : Heap} {env next : Environment}
    {tree : HybridTree N} {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (nodeRead : env "u" = some (.integer (layout.children.label top.frame.node)))
    (exit : sourceExitTimestamp before.storage.heap env = some (timestamp, next))
    (pop : sourcePopStatement timestamp next = some after) :
    SourceLoopMemory layout root target successors (finishedLoopState before top rest after) next tree rest := by
  obtain ⟨clock, timeRun, privateFrame⟩ := sourceExitTimestamp_projection top.frame.node
    (rest.map (fun slot => slot.frame)) memory.clock nodeRead exit
  have locals := sourceExitTimestamp_locals top.frame.node memory.clock nodeRead exit
  obtain ⟨storage⟩ := memory.clock.events.storage
  obtain ⟨timestampLive, _, _⟩ := optionalTimestamp_preserves memory.live memory.hierarchy.hierarchy storage timeRun
  have treeFrame := optionalTimestamp_ownedTreeFrame storage timeRun
  have timestampHierarchy := graphHierarchy_afterOwnedTreeFrame memory.hierarchy treeFrame
  have timestampGraph := graphSource_afterFrame memory.graph privateFrame
  have timestampPrivate := privateHybrid_afterFrame memory.privateState privateFrame
  let timestampState : HeapHybridState N :=
    ⟨⟨timestamp, before.storage.owners⟩,
      { before.control with clock := (hybridExit before.control top.frame.node (rest.map (fun slot => slot.frame))).clock }, before.buffers⟩
  have privateClock : PrivateHybridMemory layout.children.label layout.stack layout.visited (top :: rest) timestampState :=
    ⟨timestampPrivate.stack, timestampPrivate.visited, timestampPrivate.frames, timestampPrivate.buffers⟩
  have stackRead := (locals "stack" (by decide)).trans memory.bindings.stack
  obtain ⟨returned, actualPop⟩ := sourcePopStatement_trace stackRead pop
  obtain ⟨returnedEq, live, privateMemory⟩ := privateHybrid_pop timestampLive privateClock actualPop
  rw [returnedEq] at actualPop
  have popFrame := arrayPopLast_roleFrame privateClock.stack.array privateClock.stack.owned actualPop
  have afterTreeFrame := ownedTreeFrame_ofRole (before := ⟨timestamp, before.storage.owners⟩) (by rfl) popFrame
  refine ⟨live, graphHierarchy_afterOwnedTreeFrame timestampHierarchy afterTreeFrame, ?_,
    sourceClock_afterPrivateRole (before := ⟨timestamp, before.storage.owners⟩) clock 2 (by decide) popFrame,
    graphSource_afterRoleFrame (before := ⟨timestamp, before.storage.owners⟩) timestampGraph popFrame (by decide) (by decide),
    (ownedTreeFrame_attribute afterTreeFrame timestampHierarchy.hierarchy.children.treeOwned "virtual_root").trans
      ((ownedTreeFrame_attribute treeFrame memory.hierarchy.hierarchy.children.treeOwned "virtual_root").trans memory.rootRead),
    loopBindings_afterLocals memory.bindings (fun name _ _ _ nts => locals name nts)⟩
  exact ⟨privateMemory.stack, by simpa [finishedLoopState, hybridExit_visited, timestampState] using privateMemory.visited,
    by simp [finishedLoopState, hybridExit_stack], rfl⟩

end LNF.Reducible.DfsD3
