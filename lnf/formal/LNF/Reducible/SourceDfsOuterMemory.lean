module

public import LNF.Reducible.SourceDfsCalleeStackStart

public section

/-! Current BEFORE outer-call representations and literal fresh visited set.
    No ci, stack, initial control, desired attached tree or future memory occurs
    in the inputs. Allocation transports current views on the SAME heap. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

structure SourceOuterBindings (env : Environment) (layout : SourceLoopLayout N) (source target : N) : Prop where
  tree : env "dfs_tree" = some (.reference layout.children.tree)
  graph : env "succ" = some (.reference layout.graph)
  intervals : env "dfs_int" = some (.reference layout.intervals)
  reverse : env "dfs_revint" = some (.reference layout.reverse)
  source : env "x" = some (.integer (layout.children.label source))
  target : env "y" = some (.integer (layout.children.label target))

theorem outerBindings_afterLocal {env : Environment} {layout : SourceLoopLayout N} {source target : N}
    (bindings : SourceOuterBindings env layout source target) (name : String) (value : Value)
    (localName : name ∉ ["dfs_tree", "succ", "dfs_int", "dfs_revint", "x", "y"]) :
    SourceOuterBindings (bindEnvironment env name value) layout source target := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at localName
  rcases localName with ⟨a, b, c, d, e, f⟩
  exact ⟨by simpa [bindEnvironment, Ne.symm a] using bindings.tree,
    by simpa [bindEnvironment, Ne.symm b] using bindings.graph,
    by simpa [bindEnvironment, Ne.symm c] using bindings.intervals,
    by simpa [bindEnvironment, Ne.symm d] using bindings.reverse,
    by simpa [bindEnvironment, Ne.symm e] using bindings.source,
    by simpa [bindEnvironment, Ne.symm f] using bindings.target⟩

structure SourceOuterMemory (layout : SourceLoopLayout N) (root source target : N)
    (successors : N → List N) (state : OwnedHeap) (env : Environment) (tree : HybridTree N)
    (clock : HybridClock N) : Prop where
  live : StorageLive state
  hierarchy : GraphHierarchy state layout.children layout.parent root tree
  events : ClockEventMemory state (loopClockLayout layout) clock
  graph : GraphSourceMemory state (loopGraphLayout layout) root successors
  rootRead : readAttribute state.heap (.reference layout.children.tree) "virtual_root" = some (.integer (layout.children.label root))
  nilOnlyRoot : ∀ node, tree.parent node = none → node = root
  bindings : SourceOuterBindings env layout source target

theorem sourceOuter_afterLocal {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {state : OwnedHeap} {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (memory : SourceOuterMemory layout root source target successors state env tree clock)
    (name : String) (value : Value) (localName : name ∉ ["dfs_tree", "succ", "dfs_int", "dfs_revint", "x", "y"]) :
    SourceOuterMemory layout root source target successors state (bindEnvironment env name value) tree clock :=
  ⟨memory.live, memory.hierarchy, memory.events, memory.graph, memory.rootRead, memory.nilOnlyRoot,
    outerBindings_afterLocal memory.bindings name value localName⟩

theorem sourceOuter_allocate {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {before after : OwnedHeap} {env : Environment} {tree : HybridTree N}
    {clock : HybridClock N} {address : Nat} {role : StorageRole} {object : Object}
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (run : allocateOwned before address role object = some after) :
    SourceOuterMemory layout root source target successors after env tree clock := by
  have privateFrame := privateStorageFrame_allocation memory.live run
  have treeFrame := ownedTreeFrame_allocation memory.live run
  exact ⟨allocateOwned_live memory.live run, graphHierarchy_afterOwnedTreeFrame memory.hierarchy treeFrame,
    clockEvent_afterAllocation memory.live memory.events run, graphSource_afterFrame memory.graph privateFrame,
    (ownedTreeFrame_attribute treeFrame memory.hierarchy.hierarchy.children.treeOwned "virtual_root").trans memory.rootRead,
    memory.nilOnlyRoot, memory.bindings⟩

@[expose] def sourceVisitedStartStatement (before : OwnedHeap) (env : Environment) (address : Nat) :
    Option (OwnedHeap × Environment) := do
  let after ← allocateOwned before address privateVisitedRole (.set [])
  pure (after, bindEnvironment env "visited" (.reference address))

theorem sourceVisitedStart_projection {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {before after : OwnedHeap} {env next : Environment} {tree : HybridTree N}
    {clock : HybridClock N}
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (run : sourceVisitedStartStatement before env layout.visited = some (after, next)) :
    SourceOuterMemory layout root source target successors after next tree clock ∧
      PrivateVisitedMemory after layout.children.label layout.visited [] ∧
      next "visited" = some (.reference layout.visited) := by
  cases allocate : allocateOwned before layout.visited privateVisitedRole (.set []) with
  | none => simp [sourceVisitedStartStatement, allocate] at run
  | some allocated =>
    have same : allocated = after ∧ bindEnvironment env "visited" (.reference layout.visited) = next := by
      simpa [sourceVisitedStartStatement, allocate] using run
    rcases same with ⟨heapEq, envEq⟩
    subst allocated
    subst next
    exact ⟨sourceOuter_afterLocal (sourceOuter_allocate memory allocate) "visited" (.reference layout.visited) (by decide),
      privateVisited_allocate layout.children.label layout.visited allocate, by simp [bindEnvironment]⟩

@[expose] def sourceOuterParentMemory {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {state : OwnedHeap} {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (memory : SourceOuterMemory layout root source target successors state env tree clock) :
    TreeParentMemory tree.parent state.heap :=
  ⟨layout.children.label, layout.children.label_injective, .reference layout.children.tree, .reference layout.parent,
    memory.hierarchy.hierarchy.parentField, memory.hierarchy.hierarchy.parentReads⟩

theorem sourceOuterRootMemory {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {state : OwnedHeap} {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (memory : SourceOuterMemory layout root source target successors state env tree clock) :
    TreeRootMemory (sourceOuterParentMemory memory) root :=
  ⟨memory.rootRead, memory.nilOnlyRoot⟩

theorem sourceOuter_guard_read {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {state : OwnedHeap} {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (memory : SourceOuterMemory layout root source target successors state env tree clock) :
    evaluateGuard state.heap env insertionProgram.returnGuard = some (decide (clock.pre target < clock.post source)) := by
  simp only [evaluateGuard, insertionProgram, evaluate, memory.bindings.intervals,
    memory.bindings.source, memory.bindings.target]
  change (do
    let left ← intervalSlotRead state.heap (.reference layout.intervals) (layout.children.label source) 1
    let right ← intervalSlotRead state.heap (.reference layout.intervals) (layout.children.label target) 0
    compareValues .greater left right) = some (decide (clock.pre target < clock.post source))
  have sourceRead : intervalSlotRead state.heap (.reference layout.intervals) (layout.children.label source) 1 =
      some (.integer (clock.post source)) := (clockEvent_slotRead memory.events source).2
  have targetRead : intervalSlotRead state.heap (.reference layout.intervals) (layout.children.label target) 0 =
      some (.integer (clock.pre target)) := (clockEvent_slotRead memory.events target).1
  simp [sourceRead, targetRead, compareValues, Int.ofNat_lt]

end LNF.Reducible.DfsD3
