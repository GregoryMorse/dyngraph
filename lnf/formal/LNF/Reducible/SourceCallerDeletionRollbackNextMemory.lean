module

public import LNF.Reducible.SourceCallerDeletionReturnOperands
public import LNF.Reducible.SourceCallerDeletionRollbackCurrentJungle

public section

/-! Full next-call memory after the actual optional deletion rollback, including
re-evaluation of the actual role14 tuple for arbitrary next fixed vertices.
Rejection decision control and accepted-update history remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceCallerDeletionRollback_nextMemory {V : Type u} {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before deleted captured probed restored after : OwnedHeap} {env : Environment}
    {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {tuple pred : Nat} {kind : Value} {moved : Option Nat} {snapshot : Option DfsRestoreInputs} {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred)
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (reads : DfsSnapshotReads before.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data)
    (mode : readAttribute before.heap (.reference layout.children.tree) "use_depth" = some (.boolean false) →
      readAttribute before.heap (.reference layout.children.tree) "level" = none)
    (tupleMemory : SourceRebuildReturnMemory before tuple layout.children.tree layout.intervals layout.reverse)
    (remove : SourceCallerEdgeRun .remove layout.graph pred (layout.children.label (some x)) (layout.children.label (some y)) before deleted)
    (prepare : SourceCallerDeletionPrepareRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse
      (layout.children.label (some x)) (layout.children.label (some y)) deleted kind moved snapshot captured)
    (probe : SourceDeletionWholeRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred
      (layout.children.label (some x)) (layout.children.label (some y)) captured probed)
    (restore : SourceCallerMaybeRestoreRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse snapshot probed restored)
    (reinsert : SourceCallerEdgeRun .add layout.graph pred (layout.children.label (some x)) (layout.children.label (some y)) restored after) (nextSource nextTarget : V) :
    ∃ childCell intervalCell : Option V → Nat, ∃ current : Option V → List (Option V), ∃ nextEnv,
      sourceDfsOuterCallEnvironment after.heap tuple layout.graph
        (layout.children.label (some nextSource)) (layout.children.label (some nextTarget)) = some nextEnv ∧
      SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some nextSource) (some nextTarget)
        current after nextEnv tree clock ∧
      SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some nextSource) (some nextTarget)
        current after (bindEnvironment nextEnv "pred" (.reference pred)) tree clock ∧
      (∀ a b : V, some b ∈ current (some a) ↔ some b ∈ successors (some a)) ∧
      tree.parent = jungleSourceParent J ∧ clock.pre = J.pre ∧ clock.post = J.post ∧
      SourceRebuildReturnMemory after tuple layout.children.tree layout.intervals layout.reverse ∧
      CallerGraphStorage after layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred := by
  obtain ⟨childCell, intervalCell, current, finalMemory, members, finalParents, finalPre, finalPost, finalStorage⟩ :=
    sourceCallerDeletionRollback_currentJungle storage memory parents pre post reads mode remove prepare probe restore reinsert
  have field : readAttribute before.heap (.reference layout.children.tree) "succ" = some (.reference layout.children.dictionary) :=
    memory.hierarchy.hierarchy.children.fieldRead
  obtain ⟨finalTuple, currentOperands⟩ :=
    sourceCallerDeletionRollback_returnOperands storage field tupleMemory remove prepare probe restore reinsert
  obtain ⟨nextEnv, evaluated, bindings, deletionBindings⟩ :=
    sourceCallerDeletionRollback_nextBindings storage field tupleMemory remove prepare probe restore reinsert (some nextSource) (some nextTarget)
  have nextMemory : SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some nextSource) (some nextTarget)
      current after nextEnv tree clock :=
    ⟨finalMemory.live, finalMemory.hierarchy, finalMemory.events, finalMemory.graph, finalMemory.rootRead, finalMemory.nilOnlyRoot, ⟨bindings.tree, bindings.graph, bindings.intervals, bindings.reverse, bindings.source, bindings.target⟩⟩
  have deletionMemory : SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some nextSource) (some nextTarget)
      current after (bindEnvironment nextEnv "pred" (.reference pred)) tree clock :=
    ⟨finalMemory.live, finalMemory.hierarchy, finalMemory.events, finalMemory.graph, finalMemory.rootRead, finalMemory.nilOnlyRoot, ⟨deletionBindings.tree, deletionBindings.graph, deletionBindings.intervals, deletionBindings.reverse, deletionBindings.source, deletionBindings.target⟩⟩
  exact ⟨childCell, intervalCell, current, nextEnv, evaluated, nextMemory, deletionMemory,
    members, finalParents, finalPre, finalPost, finalTuple, finalStorage⟩

end LNF.Reducible.DfsD3
