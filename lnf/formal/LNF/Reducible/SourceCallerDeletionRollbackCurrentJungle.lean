module

public import LNF.Reducible.SourceDfsRestoredOuterGraph
public import LNF.Reducible.SourceDfsCallerMovedCapture
import LNF.Reducible.SourceDfsCallerOptionalRestore
import LNF.Reducible.SourceDfsCallerOptionalRollback

public section

/-! Actual fixed-vertex caller remove/classify/optional-capture/probe/optional-
restore/reinsert, for BOTH snapshot branches. Current native sets determine the
next graph enumeration; original edge memberships and saved Jungle/clock are
retained. LNF rejection control and total caller execution remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceCallerDeletionRollback_currentJungle {V : Type u} {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before deleted captured probed restored after : OwnedHeap} {env : Environment}
    {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {pred : Nat} {kind : Value} {moved : Option Nat} {snapshot : Option DfsRestoreInputs} {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred)
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (reads : DfsSnapshotReads before.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data)
    (mode : readAttribute before.heap (.reference layout.children.tree) "use_depth" = some (.boolean false) →
      readAttribute before.heap (.reference layout.children.tree) "level" = none)
    (remove : SourceCallerEdgeRun .remove layout.graph pred (layout.children.label (some x)) (layout.children.label (some y)) before deleted)
    (prepare : SourceCallerDeletionPrepareRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse
      (layout.children.label (some x)) (layout.children.label (some y)) deleted kind moved snapshot captured)
    (probe : SourceDeletionWholeRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred
      (layout.children.label (some x)) (layout.children.label (some y)) captured probed)
    (restore : SourceCallerMaybeRestoreRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse snapshot probed restored)
    (reinsert : SourceCallerEdgeRun .add layout.graph pred (layout.children.label (some x)) (layout.children.label (some y)) restored after) :
    ∃ childCell intervalCell : Option V → Nat, ∃ current : Option V → List (Option V),
      SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some x) (some y) current after env tree clock ∧
      (∀ a b : V, some b ∈ current (some a) ↔ some b ∈ successors (some a)) ∧
      tree.parent = jungleSourceParent J ∧ clock.pre = J.pre ∧ clock.post = J.post ∧
      CallerGraphStorage after layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred := by
  obtain ⟨currentReads, treeFrame, dictionaryFrame, _, members, currentStorage⟩ :=
    sourceCallerOptionalDeletionRollback_data storage reads remove prepare probe restore reinsert
  have deletedStorage := sourceCallerEdgeRun_storage storage remove
  have deletedReads := sourceCallerEdgeRun_dfsReads reads remove
  obtain ⟨_, _, graphFrame, _⟩ :=
    sourceCallerOptionalDeletion_restoreData deletedStorage deletedReads prepare probe restore
  have integerSets : ∀ node, node ≠ none → ∃ values : List Int,
      after.heap ((loopGraphLayout layout).cell node) = some (.set (values.map Value.integer)) := by
    intro node real
    have initial : ∃ values : List Int,
        before.heap ((loopGraphLayout layout).cell node) = some (.set (values.map Value.integer)) :=
      ⟨(successors node).map layout.children.label, by simpa only [loopGraphLayout, encodeNodes, List.map_map, Function.comp_def] using memory.graph.sets node real⟩
    obtain ⟨values, deletedTyped⟩ := sourceCallerEdgeRun_integerSet initial remove
    have owned : deleted.owners ((loopGraphLayout layout).cell node) = some graphSuccessorRole := by
      rw [sourceCallerEdgeRun_owners remove]
      exact memory.graph.setsOwned node real
    have frame := (graphFrame _ _ owned (by simp [GraphPayloadRegion, graphSuccessorRole])).1
    exact sourceCallerEdgeRun_integerSet ⟨values, frame.trans deletedTyped⟩ reinsert
  obtain ⟨current, graph, membership⟩ :=
    graphSourceMemory_reordered memory.graph currentStorage.successors dictionaryFrame members integerSets
  obtain ⟨childCell, intervalCell, restoredMemory⟩ :=
    dfsSnapshotReads_restoredOuterMemory_graph memory reads currentReads treeFrame currentStorage.core graph mode
  exact ⟨childCell, intervalCell, current, restoredMemory,
    fun a b => membership (some a) (by simp) (some b), parents, pre, post, currentStorage⟩

end LNF.Reducible.DfsD3
