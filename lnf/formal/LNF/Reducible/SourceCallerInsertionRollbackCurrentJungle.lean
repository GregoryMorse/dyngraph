module

public import LNF.Reducible.SourceCallerInsertionRollbackGraph
import LNF.Reducible.SourceCallerEdgeOuterMemory
public import LNF.Reducible.SourceCallerGraphDomain

public section

/-! Full current memory after actual fixed-vertex insertion rollback.
Native graph order is decoded from the final sets; only edge membership,
semantic Jungle and timestamps are equal to their saved BEFORE values. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
open ReducibleFlow.Formal

theorem sourceCallerInsertionRollback_currentJungle {V : Type u} [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {caller : SourceRedSeqStateLayout} {successors : Option V → List (Option V)}
    {original inserted captured restored after : OwnedHeap} {env : Environment}
    {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {probed : SourceTreeEnvironment (Option V)} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    {snapshotTuple childTemporary intervalTemporary pred successor predecessor : Nat}
    (callerMemory : SourceJointCallerMemory original caller)
    (domain : SourceCallerGraphDomain original caller)
    (treeAddress : caller.dfs.tree = layout.children.tree)
    (childrenAddress : caller.dfs.successors = layout.children.dictionary)
    (intervalAddress : caller.intervals = layout.intervals)
    (reverseAddress : caller.reverse = layout.reverse)
    (graphAddress : caller.successors = layout.graph)
    (predAddress : pred = caller.predecessors)
    (memory : SourceOuterMemory layout none (some x) (some y) successors original env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (reads : DfsSnapshotReads original.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data)
    (mode : readAttribute original.heap (.reference layout.children.tree) "use_depth" = some (.boolean false) →
      readAttribute original.heap (.reference layout.children.tree) "level" = none)
    (successorRead : readSubscript original.heap (.reference layout.graph) (.integer (layout.children.label (some x))) = some (.reference successor))
    (predecessorRead : readSubscript original.heap (.reference pred) (.integer (layout.children.label (some y))) = some (.reference predecessor))
    (successorAbsent : nativeIntSetContains original.heap (.reference successor) (layout.children.label (some y)) = some false)
    (predecessorAbsent : nativeIntSetContains original.heap (.reference predecessor) (layout.children.label (some x)) = some false)
    (add : SourceCallerEdgeRun .add layout.graph pred (layout.children.label (some x)) (layout.children.label (some y)) original inserted)
    (capture : SourceDfsSnapshotRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse inserted snapshot snapshotTuple captured)
    (probe : SourceInsertionLiteralRun layout none (some x) (some y) captured env tree probed)
    (restore : SourceDfsRestoreRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse snapshot childTemporary intervalTemporary probed.storage restored)
    (withdraw : SourceCallerEdgeRun .remove layout.graph pred (layout.children.label (some x)) (layout.children.label (some y)) restored after) :
    ∃ childCell intervalCell : Option V → Nat, ∃ current : Option V → List (Option V),
      SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some x) (some y) current after env tree clock ∧
      (∀ a b : V, some b ∈ current (some a) ↔ some b ∈ successors (some a)) ∧
      tree.parent = jungleSourceParent J ∧ clock.pre = J.pre ∧ clock.post = J.post ∧
      CallerGraphStorage after layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred := by
  have storage : CallerGraphStorage original layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred := by
    simpa only [treeAddress, childrenAddress, intervalAddress, reverseAddress, graphAddress, ← predAddress] using callerMemory.storage
  have actual : SourceCallerEdgeRun .add caller.successors caller.predecessors
      (layout.children.label (some x)) (layout.children.label (some y)) original inserted := by
    simpa only [graphAddress, ← predAddress] using add
  obtain ⟨insertedSuccessors, insertedMemory, insertedCallerStorage, insertedEdges⟩ :=
    sourceCallerEdgeRun_outerMemory callerMemory domain treeAddress childrenAddress intervalAddress reverseAddress graphAddress memory actual
  have insertedStorage : CallerGraphStorage inserted layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred := by
    simpa only [← predAddress] using insertedCallerStorage
  have insertedReads := sourceCallerEdgeRun_dfsReads reads add
  obtain ⟨restoredReads, restoredTree, graphFrame, restoredStorage⟩ :=
    sourceCaptureInsertionRestore_graphData insertedStorage insertedMemory parents pre post insertedReads capture probe restore
  have finalReads := sourceCallerEdgeRun_dfsReads restoredReads withdraw
  have finalStorage := sourceCallerEdgeRun_storage restoredStorage withdraw
  obtain ⟨treeEntries, treeOrder, treeTyped⟩ := reads.treeTyped
  have insertTree := sourceCallerEdgeRun_nonSetFrame add _ _ treeTyped trivial
  have withdrawTree := sourceCallerEdgeRun_nonSetFrame withdraw _ _ (restoredTree.trans (insertTree.trans treeTyped)) trivial
  have treeFrame := withdrawTree.trans (restoredTree.trans insertTree)
  obtain ⟨succEntries, succOrder, succTyped⟩ := storage.successors.typed
  have insertGraph := sourceCallerEdgeRun_dictionaryFrame succTyped add
  have restoreGraph := (graphFrame _ _ insertedStorage.successors.owned (by simp [GraphPayloadRegion, graphDictionaryRole])).1
  have dictionaryFrame := (sourceCallerEdgeRun_dictionaryFrame (restoreGraph.trans (insertGraph.trans succTyped)) withdraw).trans
    (restoreGraph.trans insertGraph)
  have members := sourceCallerInsertionRollback_graphMembership storage successorRead predecessorRead successorAbsent predecessorAbsent add graphFrame restoredStorage withdraw
  have integerSets : ∀ node, node ≠ none → ∃ values : List Int,
      after.heap ((loopGraphLayout layout).cell node) = some (.set (values.map Value.integer)) := by
    intro node real
    have initial : ∃ values : List Int,
        original.heap ((loopGraphLayout layout).cell node) = some (.set (values.map Value.integer)) :=
      ⟨(successors node).map layout.children.label, by simpa only [loopGraphLayout, encodeNodes, List.map_map, Function.comp_def] using memory.graph.sets node real⟩
    obtain ⟨values, insertedTyped⟩ := sourceCallerEdgeRun_integerSet initial add
    have owned : inserted.owners ((loopGraphLayout layout).cell node) = some graphSuccessorRole := by
      rw [sourceCallerEdgeRun_owners add]
      exact memory.graph.setsOwned node real
    have frame := (graphFrame _ _ owned (by simp [GraphPayloadRegion, graphSuccessorRole])).1
    exact sourceCallerEdgeRun_integerSet ⟨values, frame.trans insertedTyped⟩ withdraw
  obtain ⟨current, graph, membership⟩ :=
    graphSourceMemory_reordered memory.graph finalStorage.successors dictionaryFrame members integerSets
  obtain ⟨childCell, intervalCell, restoredMemory⟩ :=
    dfsSnapshotReads_restoredOuterMemory_graph memory reads finalReads treeFrame finalStorage.core graph mode
  exact ⟨childCell, intervalCell, current, restoredMemory,
    fun a b => membership (some a) (by simp) (some b), parents, pre, post, finalStorage⟩

end LNF.Reducible.DfsD3
