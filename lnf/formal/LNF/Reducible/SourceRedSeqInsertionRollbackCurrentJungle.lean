module

public import LNF.Reducible.SourceCallerInsertionRollbackNextMemory
import LNF.Reducible.SourceCallerInsertionGraphDomain
import LNF.Reducible.SourceCallerNativeParentIncidence

public section

/-! Actual rejecting insertion control: probe callback, restore, enabled
crosscheck and withdrawal. Existing source-run data/frame results derive the
final representation; no literal-probe or crosscheck AFTER oracle is assumed.
Registration/cleanup outside the rollback fragment remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
open ReducibleFlow.Formal

theorem sourceRedSeqInsertionRollbackRun_currentJungle {V : Type u} {J : Jungle V} {x y : V}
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
    (rollback : SourceRedSeqInsertionRollbackRun caller capture (layout.children.label (some x)) (layout.children.label (some y)) data inserted after) :
    ∃ childCell intervalCell : Option V → Nat, ∃ current : Option V → List (Option V),
      SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some x) (some y) current after env tree clock ∧
      (∀ a b : V, some b ∈ current (some a) ↔ some b ∈ successors (some a)) ∧
      tree.parent = jungleSourceParent J ∧ clock.pre = J.pre ∧ clock.post = J.post ∧
      SourceJointCallerMemory after caller ∧ SourceCallerGraphDomain after caller := by
  obtain ⟨finalMemory, finalReads, treeFrame, lnfFrame, succFrame, predFrame⟩ :=
    sourceRedSeqInsertionRollbackRun_beforeEdgeData callerMemory reads insert rollback
  have insertedMemory := sourceJointCallerMemory_edge callerMemory insert
  have insertedDomain := sourceCallerEdgeRun_graphDomain callerMemory domain insert
  have finalDomain := sourceRedSeqInsertionRollbackRun_graphDomain insertedMemory insertedDomain rollback
  have members := sourceRedSeqInsertionRollbackRun_graphMembership callerMemory successorRead predecessorRead successorAbsent predecessorAbsent insert rollback
  have integerSets : ∀ node, node ≠ none → ∃ values : List Int,
      after.heap ((loopGraphLayout layout).cell node) = some (.set (values.map Value.integer)) := by
    intro node real
    have finalRow : readSubscript after.heap (.reference caller.successors) (.integer (layout.children.label node)) =
        some (.reference ((loopGraphLayout layout).cell node)) := by
      simpa only [loopGraphLayout, ← graphAddress, readSubscript, succFrame] using memory.graph.cellRead node real
    obtain ⟨values, unique, typed⟩ := finalDomain.rows caller.successors (Or.inl rfl)
      (layout.children.label node) ((loopGraphLayout layout).cell node) finalRow
    exact ⟨values, typed⟩
  have finalStorage : CallerGraphStorage after layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph caller.predecessors := by
    simpa only [treeAddress, childrenAddress, intervalAddress, reverseAddress, graphAddress] using finalMemory.storage
  have dictionaryFrame : after.heap layout.graph = original.heap layout.graph := by
    simpa only [graphAddress] using succFrame
  obtain ⟨current, graph, membership⟩ :=
    graphSourceMemory_reordered memory.graph finalStorage.successors dictionaryFrame members integerSets
  have old : DfsSnapshotReads original.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data := by
    simpa only [treeAddress, childrenAddress, intervalAddress, reverseAddress] using reads
  have currentReads : DfsSnapshotReads after.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data := by
    simpa only [treeAddress, childrenAddress, intervalAddress, reverseAddress] using finalReads
  have attributes : after.heap layout.children.tree = original.heap layout.children.tree := by
    simpa only [treeAddress] using treeFrame
  obtain ⟨childCell, intervalCell, restoredMemory⟩ :=
    dfsSnapshotReads_restoredOuterMemory_graph memory old currentReads attributes finalStorage.core graph mode
  exact ⟨childCell, intervalCell, current, restoredMemory,
    fun a b => membership (some a) (by simp) (some b), parents, pre, post, finalMemory, finalDomain⟩

end LNF.Reducible.DfsD3
