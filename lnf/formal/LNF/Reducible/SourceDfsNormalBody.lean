module

public import LNF.Reducible.SourceDfsOuterJungle

public section

/-! Complete normal body sequencing: initialized tail alone or pending entry
    followed by its initialized tail in the SAME iteration, then the actual
    while test on the final heap. Additional header observations are pure; this
    does not claim physical read-count equality or total Python execution. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u
variable {N : Type u}

inductive SourceHybridBodyStep [DecidableEq N] (layout : SourceLoopLayout N) (root : N) :
    SourceTreeEnvironment N → SourceTreeEnvironment N → Prop where
  | initialized {before after : SourceTreeEnvironment N}
      (run : SourceInitializedEffectRun layout root before.storage before.env before.tree after.storage after.env after.tree) :
      SourceHybridBodyStep layout root before after
  | pending {before middle after : SourceTreeEnvironment N} {head : Environment} {node : N}
      (header : sourceLoopHeader before.storage.heap before.env = some head)
      (nodeRead : head "u" = some (.integer (layout.children.label node)))
      (entry : SourcePendingEntryRun layout root node before.storage before.env before.tree middle.storage middle.env middle.tree)
      (tail : SourceInitializedEffectRun layout root middle.storage middle.env middle.tree after.storage after.env after.tree) :
      SourceHybridBodyStep layout root before after

theorem sourceHybridBodyStep_phases [DecidableEq N] {layout : SourceLoopLayout N} {root : N}
    {before after : SourceTreeEnvironment N} (run : SourceHybridBodyStep layout root before after) :
    Reach (SourceSuffixStep layout root) before after := by
  cases run with
  | initialized actual => exact .tail .refl (.initialized actual)
  | pending header nodeRead entry tail => exact .tail (.tail .refl (.enter header nodeRead entry)) (.initialized tail)

theorem sourceHybridBodyRun_phases [DecidableEq N] {layout : SourceLoopLayout N} {root : N}
    {before after : SourceTreeEnvironment N} (run : Reach (SourceHybridBodyStep layout root) before after) :
    Reach (SourceSuffixStep layout root) before after := by
  induction run with
  | refl => exact .refl
  | tail previous step ih => exact reach_trans ih (sourceHybridBodyStep_phases step)

inductive SourceNormalHybridCallRun [DecidableEq N] (layout : SourceLoopLayout N) (root : N)
    (before : SourceTreeEnvironment N) : SourceTreeEnvironment N → Prop where
  | call {frameAddress : Nat} {afterStack : OwnedHeap} {next : Environment} {after : SourceTreeEnvironment N}
      (stack : sourceStackStartStatement before.storage before.env frameAddress layout.stack = some (afterStack, next))
      (body : Reach (SourceHybridBodyStep layout root) ⟨afterStack, next, before.tree⟩ after)
      (exit : sourceLoopContinues after.storage.heap after.env = some false) :
      SourceNormalHybridCallRun layout root before after

theorem sourceNormalHybridCall_projection [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {before after : SourceTreeEnvironment N}
    {clock : HybridClock N}
    (memory : SourceCalleeBeforeStack layout root target startNode successors before.storage before.env before.tree clock)
    (different : target ≠ source) (parent : before.tree.parent target = some source)
    (initialFalse : TreeAncestorRun before.tree.parent target (some startNode) false)
    (run : SourceNormalHybridCallRun layout root before after) :
    ∃ state slots, state.storage = after.storage ∧
      SourceLoopMemory layout root target successors state after.env after.tree slots ∧
      state.control.stack = [] ∧ TargetEdgeFrame before.tree after.tree target := by
  cases run with
  | call stack body exit =>
    have initialMemory := sourceCallee_stack_projection memory stack
    obtain ⟨state, slots, storage, currentMemory, targetFrame, phase⟩ :=
      sourceHybridRun_projection initialMemory different parent initialFalse (sourceHybridBodyRun_phases body)
    have currentExit : sourceLoopContinues state.storage.heap after.env = some false := by simpa [storage] using exit
    have emptySlots : slots = [] := by
      cases slots with
      | nil => rfl
      | cons top rest =>
        have continues := sourceLoopContinues_nonempty currentMemory
        rw [currentExit] at continues
        cases continues
    have empty : state.control.stack = [] := by rw [← currentMemory.privateState.frames, emptySlots]; rfl
    exact ⟨state, slots, storage, currentMemory, empty, targetFrame⟩

theorem sourceNormalHybridCall_targetRead [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {before after : SourceTreeEnvironment N}
    {clock : HybridClock N}
    (memory : SourceCalleeBeforeStack layout root target startNode successors before.storage before.env before.tree clock)
    (different : target ≠ source) (parent : before.tree.parent target = some source)
    (initialFalse : TreeAncestorRun before.tree.parent target (some startNode) false)
    (run : SourceNormalHybridCallRun layout root before after) :
    after.tree.parent target = some source ∧
      readSubscript after.storage.heap (.reference layout.parent) (.integer (layout.children.label target)) =
        some (.integer (layout.children.label source)) := by
  cases run with
  | call stack body exit =>
    exact sourceCallee_normalRun_targetRead memory different parent initialFalse stack (sourceHybridBodyRun_phases body)

variable {V : Type u}

theorem sourceOuter_jungle_normalCall_targetRead [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {started after : SourceTreeEnvironment (Option V)}
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (startup : SourceOuterStartRun layout none (some x) (some y) before env tree started)
    (call : SourceNormalHybridCallRun layout none started after) :
    after.tree.parent (some y) = some (some x) ∧
      readSubscript after.storage.heap (.reference layout.parent) (.integer (layout.children.label (some y))) =
        some (.integer (layout.children.label (some x))) ∧ J.parent y ≠ some x := by
  obtain ⟨startNode, callee, different, parent, initialFalse, forward, notOld⟩ :=
    sourceOuterStart_jungle_projection memory parents pre post startup
  obtain ⟨parent, actualRead⟩ := sourceNormalHybridCall_targetRead callee different parent initialFalse call
  exact ⟨parent, actualRead, notOld⟩

theorem sourceOuter_jungle_normalCall_changed [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {started after : SourceTreeEnvironment (Option V)}
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (startup : SourceOuterStartRun layout none (some x) (some y) before env tree started)
    (call : SourceNormalHybridCallRun layout none started after) :
    readSubscript after.storage.heap (.reference layout.parent) (.integer (layout.children.label (some y))) ≠
      readSubscript before.heap (.reference layout.parent) (.integer (layout.children.label (some y))) := by
  cases call with
  | call stack body exit =>
    exact sourceOuterStart_jungle_actualParentChanged memory parents pre post startup stack (sourceHybridBodyRun_phases body)

end LNF.Reducible.DfsD3
