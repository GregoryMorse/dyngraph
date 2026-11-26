module

public import LNF.Reducible.SourceJointCallerInsertionHistory

public section

/-! Actual insertion DFS caller adapter. Constructor carries ordinary BEFORE
    Jungle/payload/env/graph reads and literal source execution, NEVER owners
    or SourceOuterMemory. Current source metadata is derived from actual caller
    storage. Fresh restored row addresses may choose a new before-call layout. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

inductive SourceCallerInsertionDfsRun (tree children intervals reverse graph : Nat) (source target : Int)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | execute {V : Type} [DecidableEq V] {J : Jungle V} {x y : V}
      {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
      {env : Environment} {hierarchy : HybridTree (Option V)} {clock : HybridClock (Option V)} {after : SourceTreeEnvironment (Option V)}
      (treeAddress : layout.children.tree = tree) (childAddress : layout.children.dictionary = children)
      (intervalAddress : layout.intervals = intervals) (reverseAddress : layout.reverse = reverse) (graphAddress : layout.graph = graph)
      (sourceLabel : layout.children.label (some x) = source) (targetLabel : layout.children.label (some y) = target)
      (graphReads : GraphInputReads before.heap (loopGraphLayout layout) none successors)
      (reads : SourceOuterReads layout none (some x) (some y) before.heap env hierarchy clock)
      (parents : hierarchy.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
      (actual : SourceInsertionLiteralRun layout none (some x) (some y) before env hierarchy after) :
      SourceCallerInsertionDfsRun tree children intervals reverse graph source target before after.storage

theorem sourceCallerInsertionDfsRun_result {before after : OwnedHeap} {tree children intervals reverse graph pred : Nat} {source target : Int}
    (storage : CallerGraphStorage before tree children intervals reverse graph pred)
    (run : SourceCallerInsertionDfsRun tree children intervals reverse graph source target before after) :
    CallerGraphStorage after tree children intervals reverse graph pred ∧ SnapshotPayloadFrame before after ∧ GraphPayloadFrame before after ∧ after.heap tree = before.heap tree := by
  cases run with
  | @execute V instanceV J x y layout successors env hierarchy clock produced treeAddress childAddress intervalAddress reverseAddress graphAddress sourceLabel targetLabel graphReads reads parents pre post actual =>
    have shaped : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred := by
      simpa only [treeAddress,childAddress,intervalAddress,reverseAddress,graphAddress] using storage
    have initial := callerGraphStorage_successors shaped
    have joint := maintainedStorage_currentJoint initial rfl graphReads
    have memory := jointBackendStorage_outerMemory joint reads
    have history := sourceInsertionLiteral_sourceHistory initial memory parents pre post actual
    have current := sourceMaintainedHistory_projection initial history
    have graphFrame := sourceInsertionLiteral_graphFrame initial memory parents pre post actual
    have snapshotFrame := sourceInsertionLiteral_snapshotFrame initial memory parents pre post actual
    have caller : CallerGraphStorage produced.storage layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred :=
      ⟨current.core,graphPayloadFrame_registry shaped.successors graphFrame,graphPayloadFrame_registry shaped.predecessors graphFrame⟩
    obtain ⟨entries,order,typed⟩ := shaped.core.fields.attributes
    have treeFrame := sourceMaintainedHistory_attributeFrame initial typed history
    exact ⟨by simpa only [treeAddress,childAddress,intervalAddress,reverseAddress,graphAddress] using caller,
      snapshotFrame,graphFrame,by simpa only [treeAddress] using treeFrame⟩

theorem sourceCallerInsertionDfsRun_saved {before after : OwnedHeap} {tree children intervals reverse graph pred : Nat} {source target : Int}
    {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before tree children intervals reverse graph pred)
    (saved : SnapshotSavedMemory before snapshot) (contents : DfsSnapshotContents before.heap snapshot data)
    (run : SourceCallerInsertionDfsRun tree children intervals reverse graph source target before after) :
    SnapshotSavedMemory after snapshot ∧ DfsSnapshotContents after.heap snapshot data := by
  have frame := (sourceCallerInsertionDfsRun_result storage run).2.1
  exact ⟨snapshotSavedMemory_payloadFrame saved frame,snapshotContents_payloadFrame saved contents frame⟩

theorem sourceLnfInsertionCallbackProbe_ownedFrame {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {layout : SourceLnfStateLayout}
    {treeChildren reverse succ : Nat} {x y : Int} {outcome : SourceLnfInsertionOutcome}
    (storage : CallerGraphStorage before capture.tree treeChildren capture.overlay.intervals reverse succ capture.pred)
    (memory : SourceLnfStateMemory before layout)
    (run : SourceLnfInsertionCallbackRun capture layout x y false before after outcome) : StoredRegionFrame before after (fun _ => True) := by
  have objects := (sourceLnfInsertionCallbackRun_probe storage memory run rfl).2.1
  cases run with
  | execute make unpack allocate search finish =>
    have effects : SourceLnfEffectHistory before _ := sourceLnfEffectHistory_trans (sourceLnfMake_effectHistory make)
      (.allocate allocate (sourceLnfInsertionSearchRun_effects search))
    have owners := sourceLnfEffectHistory_oldOwners storage.core.live effects
    have same := (sourceLnfInsertionFinishRun_probe finish rfl).1
    subst after
    intro address role owned member
    obtain ⟨object,typed⟩ := storage.core.live address role owned
    exact ⟨objects _ _ typed,(owners _ _ owned).trans owned.symm⟩

theorem sourceJointCallerMemory_insertionDfs {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {source target : Int}
    (memory : SourceJointCallerMemory before layout)
    (run : SourceCallerInsertionDfsRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse layout.successors source target before after) : SourceJointCallerMemory after layout := by
  have result := sourceCallerInsertionDfsRun_result memory.storage run
  have frame := result.2.1
  have tuple := frame _ _ memory.tupleOwned (by simp [SnapshotPayloadRegion])
  exact ⟨result.1,sourceCallerDfsTupleMemory_afterPayloadFrame memory.dfsTuple frame,
    sourceLnfStateMemory_afterFrame memory.lnf (sourceLnfStateMemory_payloadFrame memory.lnf frame),
    tuple.2.trans memory.tupleOwned,tuple.1.trans memory.tupleTyped⟩

end LNF.Reducible.DfsD3
