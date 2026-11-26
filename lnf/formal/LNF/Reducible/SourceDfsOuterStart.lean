module

public import LNF.Reducible.SourceDfsOuterMemory

public section

/-! Literal outer startup order and actual callee argument evaluation.
    Result Tree indices are computed from current pred/y and SAME remove/add.
    LCA return, ci/time values and callee current memory are outputs. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

inductive SourceOuterLcaRun (heap : Heap) (env : Environment) : Environment → Prop where
  | call {tree source target result : Value}
      (treeRead : env "dfs_tree" = some tree) (sourceRead : env "x" = some source)
      (targetRead : env "y" = some target) (run : HeapTreeLcaRun heap tree source target result) :
      SourceOuterLcaRun heap env (bindEnvironment env "r" result)

theorem sourceOuterLca_projection {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {state : OwnedHeap} {env next : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (memory : SourceOuterMemory layout root source target successors state env tree clock)
    (run : SourceOuterLcaRun state.heap env next) :
    ∃ path startNode, SourceOuterMemory layout root source target successors state next tree clock ∧
      next "r" = some (.integer (layout.children.label startNode)) ∧
      TreeLcaCollectRun tree.parent (some target) [] path ∧ TreeLcaSeekRun tree.parent root path source startNode := by
  cases run with
  | call treeRead sourceRead targetRead actual =>
    have treeEq := Option.some.inj (treeRead.symm.trans memory.bindings.tree)
    have sourceEq := Option.some.inj (sourceRead.symm.trans memory.bindings.source)
    have targetEq := Option.some.inj (targetRead.symm.trans memory.bindings.target)
    rw [treeEq, sourceEq, targetEq] at actual
    obtain ⟨path, startNode, output, collect, seek⟩ := heapTreeLcaRun_parent
      (sourceOuterParentMemory memory) (sourceOuterRootMemory memory) source target _ actual
    refine ⟨path, startNode, ?_, ?_, collect, seek⟩
    · exact sourceOuter_afterLocal memory "r" _ (by decide)
    · simpa [bindEnvironment, sourceOuterParentMemory] using congrArg some output

inductive SourceOuterReparentRun (layout : SourceLoopLayout N) (root source target oldParent : N)
    (heap : Heap) (env : Environment) : Heap → Prop where
  | run {middle after : Heap}
      (treeRead : env "dfs_tree" = some (.reference layout.children.tree))
      (sourceRead : env "x" = some (.integer (layout.children.label source)))
      (targetRead : env "y" = some (.integer (layout.children.label target)))
      (rootRead : readAttribute heap (.reference layout.children.tree) "virtual_root" = some (.integer (layout.children.label root)))
      (parentField : readAttribute heap (.reference layout.children.tree) "pred" = some (.reference layout.parent))
      (parentRead : readSubscript heap (.reference layout.parent) (.integer (layout.children.label target)) =
        some (.integer (layout.children.label oldParent)))
      (remove : TreeRemoveWriteRun heap (.reference layout.children.tree) (layout.children.label oldParent)
        (layout.children.label target) (layout.children.label root) middle)
      (add : TreeAddWriteRun middle (.reference layout.children.tree) (layout.children.label source)
        (layout.children.label target) (layout.children.label root) after) :
      SourceOuterReparentRun layout root source target oldParent heap env after

theorem sourceOuterReparent_projection [DecidableEq N] {layout : SourceLoopLayout N} {root source target oldParent : N}
    {successors : N → List N} {state : OwnedHeap} {after : Heap} {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (memory : SourceOuterMemory layout root source target successors state env tree clock)
    (run : SourceOuterReparentRun layout root source target oldParent state.heap env after) :
    SourceOuterMemory layout root source target successors ⟨after, state.owners⟩ env
      (reparentedHierarchy tree root oldParent source target) clock ∧
      ClockStorageFrame state.owners state.heap after := by
  cases run with
  | run treeRead sourceRead targetRead rootRead parentField parentRead remove add =>
    have parent := graphReparent_parentRead memory.hierarchy target oldParent parentRead
    have hierarchy := graphHierarchy_afterReparent memory.hierarchy oldParent source target parent _ _ remove add
    have live := treeAddWrite_storageLive (treeRemoveWrite_storageLive memory.live remove) add
    have frame := initialReparent_clockFrame memory.hierarchy.hierarchy.children root oldParent source target
      memory.hierarchy.rootOwner (graphHierarchy_parentOwner memory.hierarchy) memory.hierarchy.levelOwner remove add
    have privateFrame := privateStorageFrame_tree frame
    have rootFrame := (treeAddWrite_attribute_frame "virtual_root" add).trans (treeRemoveWrite_attribute_frame "virtual_root" remove)
    refine ⟨⟨live, hierarchy, clockEvent_afterTreeFrame memory.events frame,
      graphSource_afterFrame memory.graph privateFrame, rootFrame.trans memory.rootRead, ?_, memory.bindings⟩, frame⟩
    intro node nil
    by_cases same : node = target
    · simp [reparentedHierarchy, changedParent, same] at nil
    · apply memory.nilOnlyRoot node
      simpa [reparentedHierarchy, changedParent, same] using nil

@[expose] def sourceInsertionDefinitions (env : Environment) (recursiveToken hybridToken : Nat) : Environment :=
  bindEnvironment (bindEnvironment env "insHybridDFSRecursive" (.local recursiveToken)) "insHybridDFS" (.local hybridToken)

@[expose] def sourceHybridCallEnvironment (env : Environment) : Option Environment := do
  let root ← env "r"
  let target ← env "y"
  let time ← env "ts"
  pure (bindEnvironment (bindEnvironment (bindEnvironment env "u" root) "t" target) "ts" time)

theorem sourceHybridCall_projection {layout : SourceLoopLayout N} {root source target startNode : N}
    {successors : N → List N} {state : OwnedHeap} {env next : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (memory : SourceOuterMemory layout root source target successors state env tree clock)
    (visited : PrivateVisitedMemory state layout.children.label layout.visited [])
    (visitedRef : env "visited" = some (.reference layout.visited))
    (rootRef : env "r" = some (.integer (layout.children.label startNode)))
    (time : SourceClockMemory state env (loopClockLayout layout) layout.window clock)
    (run : sourceHybridCallEnvironment env = some next) :
    SourceCalleeBeforeStack layout root target startNode successors state next tree clock := by
  have equal : next = bindEnvironment (bindEnvironment (bindEnvironment env "u" (.integer (layout.children.label startNode)))
      "t" (.integer (layout.children.label target))) "ts" (.integer clock.time) := by
    simpa [sourceHybridCallEnvironment, rootRef, memory.bindings.target, time.bindings.time] using run.symm
  rw [equal]
  exact ⟨memory.live, memory.hierarchy, ⟨time.events, time.ci,
    ⟨by simpa [bindEnvironment] using time.bindings.intervals, by simpa [bindEnvironment] using time.bindings.reverse,
      by simpa [bindEnvironment] using time.bindings.ci, by simp [bindEnvironment]⟩⟩,
    memory.graph, visited, memory.rootRead, by simpa [bindEnvironment] using memory.bindings.tree,
    by simpa [bindEnvironment] using memory.bindings.graph, by simpa [bindEnvironment] using visitedRef,
    by simp [bindEnvironment], by simp [bindEnvironment]⟩

inductive SourceOuterStartRun [DecidableEq N] (layout : SourceLoopLayout N) (root source target : N)
    (before : OwnedHeap) (env : Environment) (tree : HybridTree N) : SourceTreeEnvironment N → Prop where
  | start {visited windowed : OwnedHeap} {visitedEnv lcaEnv windowEnv timed callee : Environment} {after : Heap}
      {recursiveToken hybridToken : Nat} {oldParent : N}
      (visit : sourceVisitedStartStatement before env layout.visited = some (visited, visitedEnv))
      (guard : evaluateGuard visited.heap (sourceInsertionDefinitions visitedEnv recursiveToken hybridToken)
        insertionProgram.returnGuard = some false)
      (lca : SourceOuterLcaRun visited.heap (sourceInsertionDefinitions visitedEnv recursiveToken hybridToken) lcaEnv)
      (window : ClockWindowBuildRun visited lcaEnv (loopClockLayout layout) source target layout.window windowed windowEnv)
      (reparent : SourceOuterReparentRun layout root source target oldParent windowed.heap windowEnv after)
      (time : timeFromWindow after windowEnv = some timed)
      (call : sourceHybridCallEnvironment timed = some callee) :
      SourceOuterStartRun layout root source target before env tree
        ⟨⟨after, windowed.owners⟩, callee, reparentedHierarchy tree root oldParent source target⟩

theorem sourceOuterStart_projection [DecidableEq N] {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {before : OwnedHeap} {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    {after : SourceTreeEnvironment N}
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (run : SourceOuterStartRun layout root source target before env tree after) :
    ∃ path startNode, SourceCalleeBeforeStack layout root target startNode successors after.storage after.env after.tree
        (seededHybridClock clock source target) ∧
      TreeLcaCollectRun tree.parent (some target) [] path ∧ TreeLcaSeekRun tree.parent root path source startNode ∧
      ¬ clock.pre target < clock.post source ∧ after.tree.parent target = some source := by
  cases after with
  | mk afterStorage afterEnv afterTree =>
    cases run with
    | @start visited windowed visitedEnv lcaEnv windowEnv timed callee after recursiveToken hybridToken oldParent visit guard lca window reparent time call =>
      obtain ⟨visitedMemory, visitedView, visitedRef⟩ := sourceVisitedStart_projection memory visit
      have definedMemory := sourceOuter_afterLocal
        (sourceOuter_afterLocal visitedMemory "insHybridDFSRecursive" (.local recursiveToken) (by decide))
        "insHybridDFS" (.local hybridToken) (by decide)
      have guardRead := sourceOuter_guard_read definedMemory
      have active : ¬ clock.pre target < clock.post source :=
        of_decide_eq_false (Option.some.inj (guardRead.symm.trans guard))
      obtain ⟨path, startNode, lcaMemory, rootRef, collect, seek⟩ := sourceOuterLca_projection definedMemory lca
      obtain ⟨live, events, windowView, intervals, reverse, windowRef, privateFrame⟩ :=
        clockWindowBuild_projection lcaMemory.live lcaMemory.events lcaMemory.bindings.intervals lcaMemory.bindings.reverse window
      have allocatedMemory : SourceOuterMemory layout root source target successors windowed lcaEnv tree
          (seededHybridClock clock source target) := by
        cases window with
        | build referenceRead sourceRead targetRead allocate =>
          have allocated := sourceOuter_allocate lcaMemory allocate
          exact ⟨allocated.live, allocated.hierarchy, events, allocated.graph, allocated.rootRead, allocated.nilOnlyRoot, allocated.bindings⟩
      have envEq : windowEnv = bindEnvironment lcaEnv "ci" (.reference layout.window) := by
        cases window
        rfl
      have windowMemory : SourceOuterMemory layout root source target successors windowed windowEnv tree
          (seededHybridClock clock source target) := by
        rw [envEq]
        exact sourceOuter_afterLocal allocatedMemory "ci" (.reference layout.window) (by decide)
      obtain ⟨reparentMemory, treeFrame⟩ := sourceOuterReparent_projection windowMemory reparent
      have afterVisited := privateVisited_afterFrame (privateVisited_afterFrame visitedView privateFrame)
        (privateStorageFrame_tree treeFrame)
      have afterWindow := clockWindow_afterTreeFrame windowView treeFrame
      have timeMemory := timeFromWindow_projection reparentMemory.events afterWindow intervals reverse windowRef time
      have timedEq : timed = bindEnvironment windowEnv "ts" (.integer (clock.post source)) := by
        have low := (clockWindow_slotReads afterWindow).1
        simpa [timeFromWindow, windowRef, low, seededHybridClock] using time.symm
      have timedMemory : SourceOuterMemory layout root source target successors ⟨after, windowed.owners⟩ timed
          (reparentedHierarchy tree root oldParent source target) (seededHybridClock clock source target) := by
        rw [timedEq]
        exact sourceOuter_afterLocal reparentMemory "ts" (.integer (clock.post source)) (by decide)
      have afterVisitedRef : timed "visited" = some (.reference layout.visited) := by
        cases lca with
        | call treeRead sourceRead targetRead actual =>
          simpa [timedEq, envEq, bindEnvironment, sourceInsertionDefinitions] using visitedRef
      have afterRootRef : timed "r" = some (.integer (layout.children.label startNode)) := by
        simpa [timedEq, envEq, bindEnvironment] using rootRef
      have calleeMemory := sourceHybridCall_projection timedMemory afterVisited afterVisitedRef afterRootRef timeMemory call
      exact ⟨path, startNode, calleeMemory, collect, seek, active,
        by simp [reparentedHierarchy, changedParent]⟩

theorem sourceOuterStart_parent_effect [DecidableEq N] {layout : SourceLoopLayout N} {root source target : N}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree N} {after : SourceTreeEnvironment N}
    (run : SourceOuterStartRun layout root source target before env tree after) :
    after.tree.parent = changedParent tree.parent target source := by
  cases after
  cases run
  rfl

end LNF.Reducible.DfsD3
