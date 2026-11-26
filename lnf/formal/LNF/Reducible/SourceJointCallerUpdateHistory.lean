module

public import LNF.Reducible.SourceLnfAcceptedCommitMetadata

public section

/-! Current joint caller metadata, separated from initializer-only graph
    literal values. Supported ACTUAL commit/repair-prefix/register/cleanup and
    selected graph updates derive this current domain from the SAME constructor.
    Whole accepted dispatch/DFS/new-node caller coverage remains open. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure SourceJointCallerMemory (state : OwnedHeap) (layout : SourceRedSeqStateLayout) : Prop where
  storage : CallerGraphStorage state layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse layout.successors layout.predecessors
  dfsTuple : SourceCallerDfsTupleMemory state layout.dfsTuple layout.dfs.tree layout.intervals layout.reverse
  lnf : SourceLnfStateMemory state layout.lnf
  tupleOwned : state.owners layout.tuple = some (.privateStorage 34)
  tupleTyped : state.heap layout.tuple = some (.array (sourceRedSeqStateTuple layout))

theorem sourceRedSeqStateMemory_current {state : OwnedHeap} {layout : SourceRedSeqStateLayout} {root : Int}
    (memory : SourceRedSeqStateMemory state layout root) : SourceJointCallerMemory state layout :=
  ⟨memory.storage,memory.dfsTuple,memory.lnf,memory.tupleOwned,memory.tupleTyped⟩

@[expose] def sourceJointCallerCapture (layout : SourceRedSeqStateLayout) (capture : SourceLnfClosureCapture) : SourceLnfClosureCapture :=
  sourceLnfStateCapture layout.lnf {capture with tree := layout.dfs.tree, pred := layout.predecessors, overlay := {capture.overlay with intervals := layout.intervals}}

theorem sourceJointCallerMemory_writeHistory {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (memory : SourceJointCallerMemory before layout) (run : SourceLnfMaintainedWriteHistory layout.lnf before after) : SourceJointCallerMemory after layout := by
  have result := sourceLnfMaintainedWriteHistory_result memory.storage memory.lnf run
  have d := result.2.2 _ _ memory.dfsTuple.owned (by simp [SourceLnfOutsideRegion])
  have tuple := result.2.2 _ _ memory.tupleOwned (by simp [SourceLnfOutsideRegion])
  exact ⟨result.1,⟨d.2.trans memory.dfsTuple.owned,d.1.trans memory.dfsTuple.typed⟩,result.2.1,
    tuple.2.trans memory.tupleOwned,tuple.1.trans memory.tupleTyped⟩

theorem sourceJointCallerMemory_repairCommit {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture} {moved : Value}
    (memory : SourceJointCallerMemory before layout)
    (run : SourceLnfDeletionRepairCommitPrefixRun layout.lnf (sourceJointCallerCapture layout capture) moved before after) : SourceJointCallerMemory after layout := by
  have result := sourceLnfDeletionRepairCommitPrefixRun_result memory.storage memory.lnf run
  have d := result.2.2 _ _ memory.dfsTuple.owned (by simp [SourceLnfOutsideRegion])
  have tuple := result.2.2 _ _ memory.tupleOwned (by simp [SourceLnfOutsideRegion])
  exact ⟨result.1,⟨d.2.trans memory.dfsTuple.owned,d.1.trans memory.dfsTuple.typed⟩,result.2.1,
    tuple.2.trans memory.tupleOwned,tuple.1.trans memory.tupleTyped⟩

theorem sourceJointCallerMemory_graphMutation {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {dictionary : Nat}
    (memory : SourceJointCallerMemory before layout) (selected : dictionary = layout.successors ∨ dictionary = layout.predecessors)
    (run : SourceGraphMutationRun dictionary before after) : SourceJointCallerMemory after layout := by
  have registry : GraphCellRegistry before dictionary := by
    rcases selected with rfl | rfl
    · exact memory.storage.successors
    · exact memory.storage.predecessors
  have frame := sourceGraphMutation_snapshotFrame memory.storage.core.live registry run
  have tuple := frame _ _ memory.tupleOwned (by simp [SnapshotPayloadRegion])
  exact ⟨callerGraphStorage_mutation memory.storage selected run,
    sourceCallerDfsTupleMemory_afterPayloadFrame memory.dfsTuple frame,
    sourceLnfStateMemory_afterFrame memory.lnf (sourceLnfStateMemory_payloadFrame memory.lnf frame),
    tuple.2.trans memory.tupleOwned,tuple.1.trans memory.tupleTyped⟩

inductive SourceJointCallerUpdateHistory (layout : SourceRedSeqStateLayout) : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceJointCallerUpdateHistory layout state state
  | commit {before middle after : OwnedHeap} {overlay : SourceLnfOverlayLayout} {demotes : Nat}
      (head : SourceLnfCommitOverlayRun overlay layout.lnf demotes layout.predecessors before middle)
      (tail : SourceJointCallerUpdateHistory layout middle after) : SourceJointCallerUpdateHistory layout before after
  | repairCommit {before middle after : OwnedHeap} {capture : SourceLnfClosureCapture} {moved : Value}
      (head : SourceLnfDeletionRepairCommitPrefixRun layout.lnf (sourceJointCallerCapture layout capture) moved before middle)
      (tail : SourceJointCallerUpdateHistory layout middle after) : SourceJointCallerUpdateHistory layout before after
  | register {before middle after : OwnedHeap} {node : Int}
      (head : SourceLnfAddNodeRun layout.lnf.tuple node before middle)
      (tail : SourceJointCallerUpdateHistory layout middle after) : SourceJointCallerUpdateHistory layout before after
  | cleanup {before middle after : OwnedHeap} {node : Int}
      (head : SourceLnfRemoveNodeCallRun layout.lnf.tuple node before middle)
      (tail : SourceJointCallerUpdateHistory layout middle after) : SourceJointCallerUpdateHistory layout before after
  | graph {before middle after : OwnedHeap} {dictionary : Nat}
      (selected : dictionary = layout.successors ∨ dictionary = layout.predecessors)
      (head : SourceGraphMutationRun dictionary before middle)
      (tail : SourceJointCallerUpdateHistory layout middle after) : SourceJointCallerUpdateHistory layout before after

theorem sourceJointCallerUpdateHistory_memory {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (memory : SourceJointCallerMemory before layout) (run : SourceJointCallerUpdateHistory layout before after) : SourceJointCallerMemory after layout := by
  induction run with
  | done => exact memory
  | commit head tail ih => exact ih (sourceJointCallerMemory_writeHistory memory (sourceLnfCommitOverlayRun_history head))
  | repairCommit head tail ih => exact ih (sourceJointCallerMemory_repairCommit memory head)
  | register head tail ih => exact ih (sourceJointCallerMemory_writeHistory memory (sourceLnfAddNodeRun_history memory.lnf head))
  | cleanup head tail ih => exact ih (sourceJointCallerMemory_writeHistory memory (sourceLnfRemoveNodeCallRun_history memory.lnf head))
  | graph selected head tail ih => exact ih (sourceJointCallerMemory_graphMutation memory selected head)

theorem sourceJointCallerConstructorHistory_current {origin initialized before : OwnedHeap} {layout : SourceRedSeqStateLayout} {root : Int}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout root origin initialized)
    (updates : SourceJointCallerUpdateHistory layout initialized before) : SourceJointCallerMemory before layout :=
  sourceJointCallerUpdateHistory_memory (sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init)) updates

theorem sourceJointCallerMemory_operands {state : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (memory : SourceJointCallerMemory state layout) :
    readSubscript state.heap (.reference layout.tuple) (.integer 0) = some (.reference layout.successors) ∧
    readSubscript state.heap (.reference layout.tuple) (.integer 1) = some (.reference layout.predecessors) ∧
    readSubscript state.heap (.reference layout.tuple) (.integer 2) = some (.reference layout.dfsTuple) ∧
    readSubscript state.heap (.reference layout.tuple) (.integer 3) = some (.reference layout.lnf.tuple) ∧
    sourceCallerDfsOperands state.heap layout.dfsTuple = some (layout.dfs.tree,layout.intervals,layout.reverse) ∧
    sourceLnfCallOperands state.heap layout.lnf.tuple = some (layout.lnf.counts,layout.lnf.headers,layout.lnf.types) := by
  refine ⟨?_,?_,?_,?_,sourceCallerDfsTupleMemory_operands memory.dfsTuple,sourceLnfStateMemory_callOperands memory.lnf⟩ <;>
    simp [readSubscript,memory.tupleTyped,sourceRedSeqStateTuple]

theorem sourceJointCallerConstructorHistory_reject {origin initialized before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {root : Int}
    {capture : SourceLnfClosureCapture} {args : SourceLnfDeletionArguments} {data : DfsSnapshotPayload} {outcome : SourceRedSeqRejectionOutcome}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout root origin initialized)
    (updates : SourceJointCallerUpdateHistory layout initialized before)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (reject : SourceRedSeqDeletionRejectRun (sourceJointCallerCapture layout capture) (sourceLnfStateArguments layout.lnf args)
      layout.dfs.successors layout.reverse layout.successors before after outcome) :
    SourceLnfStateFrame before after layout.lnf ∧ DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧
    SourceJointCallerMemory after layout := by
  have current := sourceJointCallerConstructorHistory_current live init updates
  have fields := sourceRedSeqDeletionRejectRun_lnfFields current.storage reads current.lnf reject
  have result := sourceRedSeqDeletionRejectRun_data current.storage reads reject
  have frame := sourceRedSeqDeletionRejectRun_payloadFrame current.storage reads reject
  have tuple := frame _ _ current.tupleOwned (by simp [SnapshotPayloadRegion])
  exact ⟨fields.1,result.1,⟨result.2.2.2.2.2,sourceCallerDfsTupleMemory_afterPayloadFrame current.dfsTuple frame,fields.2,
    tuple.2.trans current.tupleOwned,tuple.1.trans current.tupleTyped⟩⟩

end LNF.Reducible.DfsD3
