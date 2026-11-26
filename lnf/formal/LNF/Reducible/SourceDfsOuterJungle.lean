module

public import LNF.Reducible.SourceDfsOuterStart

public section

/-! Derive the initial false helper guard, different endpoints and active
    target-parent change from ordinary OLD Jungle/current reads and actual outer
    startup. No correct future Jungle or desired after-memory is supplied. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u
variable {V : Type u}

theorem jungle_forwardCross_different (J : Jungle V) (x y : V)
    (forward : J.post (some x) < J.pre (some y)) : (some y : Option V) ≠ some x := by
  intro same
  have interval := J.interval_valid (some x)
  rw [same] at forward
  omega

theorem jungle_forwardCross_notOldParent (J : Jungle V) (x y : V)
    (forward : J.post (some x) < J.pre (some y)) : J.parent y ≠ some x := by
  intro same
  have path : Reach (parentEdge J.parent) (some x) (some y) := .tail .refl ⟨y, rfl, same⟩
  have interval := (J.ancestry_intervals (some x) (some y)).mp path
  have targetInterval := J.interval_valid (some y)
  omega

theorem sourceOuterStart_jungle_projection [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {after : SourceTreeEnvironment (Option V)}
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (run : SourceOuterStartRun layout none (some x) (some y) before env tree after) :
    ∃ startNode, SourceCalleeBeforeStack layout none (some y) startNode successors after.storage after.env after.tree
        (seededHybridClock clock (some x) (some y)) ∧
      (some y : Option V) ≠ some x ∧ after.tree.parent (some y) = some (some x) ∧
      TreeAncestorRun after.tree.parent (some y) (some startNode) false ∧
      J.post (some x) < J.pre (some y) ∧ J.parent y ≠ some x := by
  obtain ⟨path, startNode, callee, collect, seek, active, targetParent⟩ := sourceOuterStart_projection memory run
  have forward : J.post (some x) < J.pre (some y) := by
    rw [pre, post] at active
    have distinct := J.events_distinct (some y) (some x)
    omega
  have afterParents : after.tree.parent = attachedSourceParent J x y := by
    rw [sourceOuterStart_parent_effect run, parents]
    exact changedParent_attached J x y
  have initialFalse : TreeAncestorRun after.tree.parent (some y) (some startNode) false := by
    rw [afterParents]
    rw [parents] at seek
    exact attached_lca_initial_guard_false J x y forward path startNode seek
  exact ⟨startNode, callee, jungle_forwardCross_different J x y forward, targetParent,
    initialFalse, forward, jungle_forwardCross_notOldParent J x y forward⟩

theorem sourceOuterStart_jungle_normalRun [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {started after : SourceTreeEnvironment (Option V)} {afterStack : OwnedHeap} {next : Environment} {frameAddress : Nat}
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (startup : SourceOuterStartRun layout none (some x) (some y) before env tree started)
    (stack : sourceStackStartStatement started.storage started.env frameAddress layout.stack = some (afterStack, next))
    (run : Reach (SourceSuffixStep layout none) ⟨afterStack, next, started.tree⟩ after) :
    after.tree.parent (some y) = some (some x) ∧
      readSubscript after.storage.heap (.reference layout.parent) (.integer (layout.children.label (some y))) =
        some (.integer (layout.children.label (some x))) ∧
      J.parent y ≠ some x := by
  obtain ⟨startNode, callee, different, targetParent, initialFalse, forward, notOld⟩ :=
    sourceOuterStart_jungle_projection memory parents pre post startup
  obtain ⟨parent, actualRead⟩ := sourceCallee_normalRun_targetRead callee different targetParent initialFalse stack run
  exact ⟨parent, actualRead, notOld⟩

theorem sourceOuterStart_jungle_actualParentChanged [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {started after : SourceTreeEnvironment (Option V)} {afterStack : OwnedHeap} {next : Environment} {frameAddress : Nat}
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (startup : SourceOuterStartRun layout none (some x) (some y) before env tree started)
    (stack : sourceStackStartStatement started.storage started.env frameAddress layout.stack = some (afterStack, next))
    (run : Reach (SourceSuffixStep layout none) ⟨afterStack, next, started.tree⟩ after) :
    readSubscript after.storage.heap (.reference layout.parent) (.integer (layout.children.label (some y))) ≠
      readSubscript before.heap (.reference layout.parent) (.integer (layout.children.label (some y))) := by
  obtain ⟨parent, actualRead, notOld⟩ := sourceOuterStart_jungle_normalRun memory parents pre post startup stack run
  intro same
  have oldRead : readSubscript before.heap (.reference layout.parent) (.integer (layout.children.label (some y))) =
      some (.integer (layout.children.label (some x))) := same.symm.trans actualRead
  have oldParent := graphReparent_parentRead memory.hierarchy (some y) (some x) oldRead
  rw [parents] at oldParent
  exact notOld (Option.some.inj oldParent)

end LNF.Reducible.DfsD3
