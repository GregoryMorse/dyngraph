module

public import LNF.Reducible.SourceRedSeqInsertionRollbackCurrentJungle

public section

/-! Actual rejecting caller current metadata supplies the actual caller tuple.
Read its operands on the final heap and derive both next literal environments;
no additional tuple hypothesis or AFTER binding certificate is required. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
open ReducibleFlow.Formal

theorem sourceRedSeqInsertionRollbackRun_nextMemory {V : Type u} {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {caller : SourceRedSeqStateLayout}
    {successors : Option V → List (Option V)} {original inserted after : OwnedHeap}
    {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {capture : SourceLnfClosureCapture} {data : DfsSnapshotPayload} {successor predecessor : Nat}
    (callerMemory : SourceJointCallerMemory original caller)
    (domain : SourceCallerGraphDomain original caller)
    (treeAddress : caller.dfs.tree = layout.children.tree)
    (childrenAddress : caller.dfs.successors = layout.children.dictionary)
    (intervalAddress : caller.intervals = layout.intervals)
    (reverseAddress : caller.reverse = layout.reverse)
    (graphAddress : caller.successors = layout.graph)
    (memory : SourceOuterMemory layout none (some x) (some y) successors original env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (reads : DfsSnapshotReads original.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data)
    (mode : readAttribute original.heap (.reference layout.children.tree) "use_depth" = some (.boolean false) →
      readAttribute original.heap (.reference layout.children.tree) "level" = none)
    (successorRead : readSubscript original.heap (.reference caller.successors) (.integer (layout.children.label (some x))) = some (.reference successor))
    (predecessorRead : readSubscript original.heap (.reference caller.predecessors) (.integer (layout.children.label (some y))) = some (.reference predecessor))
    (successorAbsent : nativeIntSetContains original.heap (.reference successor) (layout.children.label (some y)) = some false)
    (predecessorAbsent : nativeIntSetContains original.heap (.reference predecessor) (layout.children.label (some x)) = some false)
    (insert : SourceCallerEdgeRun .add caller.successors caller.predecessors
      (layout.children.label (some x)) (layout.children.label (some y)) original inserted)
    (rollback : SourceRedSeqInsertionRollbackRun caller capture (layout.children.label (some x)) (layout.children.label (some y)) data inserted after) (nextSource nextTarget : V) :
    ∃ childCell intervalCell : Option V → Nat, ∃ current : Option V → List (Option V), ∃ nextEnv,
      sourceDfsOuterCallEnvironment after.heap caller.dfsTuple layout.graph
        (layout.children.label (some nextSource)) (layout.children.label (some nextTarget)) = some nextEnv ∧
      SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some nextSource) (some nextTarget)
        current after nextEnv tree clock ∧
      SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some nextSource) (some nextTarget)
        current after (bindEnvironment nextEnv "pred" (.reference caller.predecessors)) tree clock ∧
      (∀ a b : V, some b ∈ current (some a) ↔ some b ∈ successors (some a)) ∧
      tree.parent = jungleSourceParent J ∧ clock.pre = J.pre ∧ clock.post = J.post ∧
      SourceJointCallerMemory after caller ∧ SourceCallerGraphDomain after caller := by
  obtain ⟨childCell, intervalCell, current, finalMemory, members, finalParents, finalPre, finalPost, finalCaller, finalDomain⟩ :=
    sourceRedSeqInsertionRollbackRun_currentJungle callerMemory domain treeAddress childrenAddress intervalAddress reverseAddress graphAddress
      memory parents pre post reads mode successorRead predecessorRead successorAbsent predecessorAbsent insert rollback
  have operands : sourceCallerDfsOperands after.heap caller.dfsTuple = some (layout.children.tree, layout.intervals, layout.reverse) := by
    simpa only [treeAddress, intervalAddress, reverseAddress] using sourceCallerDfsTupleMemory_operands finalCaller.dfsTuple
  have evaluatedExists : ∃ nextEnv, sourceDfsOuterCallEnvironment after.heap caller.dfsTuple layout.graph
      (layout.children.label (some nextSource)) (layout.children.label (some nextTarget)) = some nextEnv := by
    simp [sourceDfsOuterCallEnvironment, operands]
  obtain ⟨nextEnv, evaluated⟩ := evaluatedExists
  have bindings := sourceDfsOuterCallEnvironment_bindings operands evaluated
  have deletionBindings := sourceDfsOuterCallEnvironment_deletionBindings (predecessor := caller.predecessors) operands evaluated
  have nextMemory : SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some nextSource) (some nextTarget)
      current after nextEnv tree clock :=
    ⟨finalMemory.live, finalMemory.hierarchy, finalMemory.events, finalMemory.graph, finalMemory.rootRead, finalMemory.nilOnlyRoot, ⟨bindings.tree, bindings.graph, bindings.intervals, bindings.reverse, bindings.source, bindings.target⟩⟩
  have deletionMemory : SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some nextSource) (some nextTarget)
      current after (bindEnvironment nextEnv "pred" (.reference caller.predecessors)) tree clock :=
    ⟨finalMemory.live, finalMemory.hierarchy, finalMemory.events, finalMemory.graph, finalMemory.rootRead, finalMemory.nilOnlyRoot, ⟨deletionBindings.tree, deletionBindings.graph, deletionBindings.intervals, deletionBindings.reverse, deletionBindings.source, deletionBindings.target⟩⟩
  exact ⟨childCell, intervalCell, current, nextEnv, evaluated, nextMemory, deletionMemory,
    members, finalParents, finalPre, finalPost, finalCaller, finalDomain⟩

end LNF.Reducible.DfsD3
