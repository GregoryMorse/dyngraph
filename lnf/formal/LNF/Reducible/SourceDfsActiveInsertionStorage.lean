module

public import LNF.Reducible.SourceDfsActiveBodyStorage

public section

/-! Literal insertion startup/stack/body/exit derives maintained history,
    including active and early-return alternatives. Ordinary BEFORE Jungle
    data constructs callee memory; no accepted adoption/current-after interface. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u
variable {N : Type u}

theorem sourceVisitedStart_maintainedHistory {before after : OwnedHeap} {env next : Environment}
    {tree children intervals reverse graph address : Nat}
    (run : sourceVisitedStartStatement before env address = some (after, next)) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases allocate : allocateOwned before address privateVisitedRole (.set []) <;>
    simp [sourceVisitedStartStatement, allocate] at run
  obtain ⟨rfl, _⟩ := run
  exact .allocate allocate (.done _)

theorem clockWindowBuild_maintainedHistory {before after : OwnedHeap} {env next : Environment}
    {tree children intervals reverse graph address : Nat} {layout : ClockLayout N} {source target : N}
    (run : ClockWindowBuildRun before env layout source target address after next) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | build referenceRead sourceRead targetRead allocate => exact .allocate allocate (.done _)

theorem sourceOuterReparent_maintainedHistory {before : OwnedHeap} {after : Heap} {layout : SourceLoopLayout N}
    {root source target oldParent : N} {env : Environment}
    (storage : MaintainedBackendStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (run : SourceOuterReparentRun layout root source target oldParent before.heap env after) :
    MaintainedBackendHistory layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph before ⟨after, before.owners⟩ := by
  cases run with
  | run treeRead sourceRead targetRead rootRead parentField parentRead remove add =>
    have removes := treeRemoveWriteRun_maintainedHistory storage remove
    exact maintainedBackendHistory_trans removes
      (treeAddWriteRun_maintainedHistory (maintainedHistory_projection storage removes) add)

theorem sourceOuterStart_maintainedHistory [DecidableEq N] {layout : SourceLoopLayout N} {root source target : N}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree N} {after : SourceTreeEnvironment N}
    (storage : MaintainedBackendStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (run : SourceOuterStartRun layout root source target before env tree after) :
    MaintainedBackendHistory layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph before after.storage := by
  cases run with
  | start visit guard lca window reparent time call =>
    have visits := sourceVisitedStart_maintainedHistory (tree := layout.children.tree)
      (children := layout.children.dictionary) (intervals := layout.intervals) (reverse := layout.reverse) (graph := layout.graph) visit
    have windows := clockWindowBuild_maintainedHistory (tree := layout.children.tree)
      (children := layout.children.dictionary) (intervals := layout.intervals) (reverse := layout.reverse) (graph := layout.graph) window
    have initialHistory := maintainedBackendHistory_trans visits windows
    exact maintainedBackendHistory_trans initialHistory
      (sourceOuterReparent_maintainedHistory (maintainedHistory_projection storage initialHistory) reparent)

theorem sourceStackStart_maintainedHistory {before after : OwnedHeap} {env next : Environment}
    {tree children intervals reverse graph frameAddress stackAddress : Nat}
    (run : sourceStackStartStatement before env frameAddress stackAddress = some (after, next)) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases node : env "u" <;> simp [sourceStackStartStatement, node] at run
  rename_i value
  cases frame : allocateOwned before frameAddress privateFrameRole
      (.attributes (sourcePendingEntries value) ["u", "children", "idx", "in_graph_search"]) <;> simp [frame] at run
  rename_i framed
  cases stack : allocateOwned framed stackAddress privateStackRole (.array [.reference frameAddress]) <;> simp [stack] at run
  obtain ⟨rfl, _⟩ := run
  exact .allocate frame (.allocate stack (.done _))

theorem sourceLiteralHybridCall_sourceHistory [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {before after : SourceTreeEnvironment N}
    {clock : HybridClock N}
    (storage : MaintainedBackendStorage before.storage layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceCalleeBeforeStack layout root target startNode successors before.storage before.env before.tree clock)
    (different : target ≠ source) (parent : before.tree.parent target = some source)
    (initialFalse : TreeAncestorRun before.tree.parent target (some startNode) false)
    (run : SourceLiteralHybridCallRun layout root before after) :
    SourceMaintainedHistory layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph before.storage after.storage := by
  cases run with
  | call stack body exit =>
    have stacks := sourceStackStart_maintainedHistory (tree := layout.children.tree)
      (children := layout.children.dictionary) (intervals := layout.intervals) (reverse := layout.reverse) (graph := layout.graph) stack
    have stackMemory := sourceCallee_stack_projection memory stack
    exact sourceMaintainedHistory_trans (sourceMaintainedHistory_ofPrimitives stacks)
      (sourceLiteralBodyRun_sourceHistory (maintainedHistory_projection storage stacks) stackMemory different parent initialFalse body)

variable {V : Type u}

theorem sourceInsertionLiteral_sourceHistory [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {after : SourceTreeEnvironment (Option V)}
    (storage : MaintainedBackendStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (run : SourceInsertionLiteralRun layout none (some x) (some y) before env tree after) :
    SourceMaintainedHistory layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph before after.storage := by
  cases run with
  | returned visit guard => exact sourceMaintainedHistory_ofPrimitives (sourceVisitedStart_maintainedHistory visit)
  | active startup call =>
    have starts := sourceOuterStart_maintainedHistory storage startup
    obtain ⟨startNode, callee, different, parent, initialFalse, forward, notOld⟩ :=
      sourceOuterStart_jungle_projection memory parents pre post startup
    exact sourceMaintainedHistory_trans (sourceMaintainedHistory_ofPrimitives starts)
      (sourceLiteralHybridCall_sourceHistory (maintainedHistory_projection storage starts) callee different parent initialFalse call)

end LNF.Reducible.DfsD3
