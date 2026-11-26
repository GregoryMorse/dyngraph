module

public import LNF.Reducible.SourceDfsLiteralCall

public section

/-! Nil-parent uniqueness through the actual normal phase history. Mutable
clear reparents to the virtual root; it does not create a nil parent. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u
variable {N : Type u}

private theorem changedParent_nilOnlyRoot [DecidableEq N] {parent : N → Option N}
    {root target source : N} (before : ∀ node, parent node = none → node = root) :
    ∀ node, changedParent parent target source node = none → node = root := by
  intro node nil
  by_cases same : node = target
  · simp [changedParent, same] at nil
  · exact before node (by simpa [changedParent, same] using nil)

private theorem clear_nilOnlyRoot [DecidableEq N] {layout : ChildLayout N} {root node : N}
    {address index : Nat} {before after : OwnedHeap} {tree result : HybridTree N}
    (run : HeapMutableClearRun layout root node address index before tree after result)
    (initial : ∀ node, tree.parent node = none → node = root) :
    ∀ node, result.parent node = none → node = root := by
  induction run with
  | done => exact initial
  | step read remove rest ih => exact ih (changedParent_nilOnlyRoot initial)

private theorem pending_nilOnlyRoot [DecidableEq N] {layout : SourceLoopLayout N} {root node : N}
    {before after : OwnedHeap} {env next : Environment} {tree result : HybridTree N}
    (run : SourcePendingEntryRun layout root node before env tree after next result)
    (initial : ∀ node, tree.parent node = none → node = root) :
    ∀ node, result.parent node = none → node = root := by
  cases run with
  | tree => exact initial
  | graph continues header pending start capture clear nonRoot copy children =>
    exact clear_nilOnlyRoot clear initial

private theorem initialized_nilOnlyRoot [DecidableEq N] {layout : SourceLoopLayout N} {root : N}
    {before after : OwnedHeap} {env next : Environment} {tree result : HybridTree N}
    (run : SourceInitializedEffectRun layout root before env tree after next result)
    (initial : ∀ node, tree.parent node = none → node = root) :
    ∀ node, result.parent node = none → node = root := by
  cases run with
  | finish => exact initial
  | skip => exact initial
  | treePush => exact initial
  | graphPush => exact changedParent_nilOnlyRoot initial

private theorem suffix_nilOnlyRoot [DecidableEq N] {layout : SourceLoopLayout N} {root : N}
    {before after : SourceTreeEnvironment N}
    (run : Reach (SourceSuffixStep layout root) before after)
    (initial : ∀ node, before.tree.parent node = none → node = root) :
    ∀ node, after.tree.parent node = none → node = root := by
  induction run with
  | refl => exact initial
  | tail previous step ih =>
    cases step with
    | enter header nodeRead actual => exact pending_nilOnlyRoot actual ih
    | initialized actual => exact initialized_nilOnlyRoot actual ih

theorem sourceLiteralHybridCall_nilOnlyRoot [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {before after : SourceTreeEnvironment N}
    {clock : HybridClock N}
    (memory : SourceCalleeBeforeStack layout root target startNode successors before.storage before.env before.tree clock)
    (different : target ≠ source) (parent : before.tree.parent target = some source)
    (initialFalse : TreeAncestorRun before.tree.parent target (some startNode) false)
    (initial : ∀ node, before.tree.parent node = none → node = root)
    (run : SourceLiteralHybridCallRun layout root before after) :
    ∀ node, after.tree.parent node = none → node = root := by
  cases run with
  | call stack body exit =>
    have phases := sourceLiteralBodyRun_phases (sourceCallee_stack_projection memory stack)
      different parent initialFalse body
    exact suffix_nilOnlyRoot phases initial

end LNF.Reducible.DfsD3
