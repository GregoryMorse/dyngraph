module

public import LNF.Reducible.SourceRedSeqInsertionProbe

public section

/-! Complete _red_seq_add chronological CONTROL and current metadata, including
    enabled crosscheck before withdrawal/cleanup. Exact saved pre-probe DFS data
    is recovered before cleanup. Pre-operation new-node/clock inverse, valid
    reachable domain and mathematical verdict correctness remain open. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceRedSeqInsertionRollbackRun (layout : SourceRedSeqStateLayout) (capture : SourceLnfClosureCapture) (source target : Int)
    (data : DfsSnapshotPayload) (before : OwnedHeap) : OwnedHeap → Prop where
  | rollback {probed restored checked after : OwnedHeap} {snapshot : DfsRestoreInputs} {childTemporary intervalTemporary : Nat}
      (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
      (probe : SourceRedSeqInsertionProbeRun layout capture source target snapshot before probed false)
      (restore : SourceDfsRestoreRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse snapshot childTemporary intervalTemporary probed restored)
      (crosscheck : SourceCrosscheckInsertionRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse layout.successors layout.predecessors source target restored checked .returnedNone)
      (withdraw : SourceCallerEdgeRun .remove layout.successors layout.predecessors source target checked after) :
      SourceRedSeqInsertionRollbackRun layout capture source target data before after

theorem sourceRedSeqInsertionRollbackRun_result {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target : Int} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout) (run : SourceRedSeqInsertionRollbackRun layout capture source target data before after) :
    SourceJointCallerMemory after layout ∧ DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧
    after.heap layout.dfs.tree = before.heap layout.dfs.tree ∧ SourceLnfStateFrame before after layout.lnf := by
  cases run with
  | rollback reads probe restore crosscheck withdraw =>
    obtain ⟨restored,restoredReads,restoredTree,restoredGraph,restoredPayload⟩ := sourceRedSeqInsertionProbeRestore_data memory reads probe restore
    have checked := sourceCrosscheckInsertionRun_data restored.storage restoredReads crosscheck
    have checkedMemory := (sourceJointCallerMemory_insertionCrosscheck restored restoredReads crosscheck).1
    have finalReads := sourceCallerEdgeRun_dfsReads checked.1 withdraw
    obtain ⟨treeEntries,treeOrder,treeTyped⟩ := checked.1.treeTyped
    have finalTree := sourceCallerEdgeRun_nonSetFrame withdraw _ _ treeTyped trivial
    have payload := snapshotPayloadFrame_trans restoredPayload
      (snapshotPayloadFrame_trans checked.2.2.2.2 (sourceCallerEdgeRun_snapshotFrame checkedMemory.storage withdraw))
    exact ⟨sourceJointCallerMemory_edge checkedMemory withdraw,finalReads,
      finalTree.trans (checked.2.1.trans restoredTree),sourceLnfStateMemory_payloadFrame memory.lnf payload⟩

inductive SourceRedSeqInsertionOutcome where
  | returned (accepted : Bool)
  | falsePositive (diagnostic : Nat)
  | irreducibleError

inductive SourceRedSeqInsertionRun (layout : SourceRedSeqStateLayout) (capture : SourceLnfClosureCapture) (source target : Int)
    (before : OwnedHeap) : OwnedHeap → SourceRedSeqInsertionOutcome → Prop where
  | rejected {registered inserted withdrawn after : OwnedHeap} {data : DfsSnapshotPayload}
      (register : SourceCallerInsertionRegisterLoop layout [source,target] before registered)
      (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target registered inserted)
      (rollback : SourceRedSeqInsertionRollbackRun layout capture source target data inserted withdrawn)
      (cleanup : SourceCallerInsertionCleanupLoop layout [source,target] withdrawn after) : SourceRedSeqInsertionRun layout capture source target before after (.returned false)
  | accepted {registered inserted probed after : OwnedHeap} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
      (register : SourceCallerInsertionRegisterLoop layout [source,target] before registered)
      (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target registered inserted)
      (reads : DfsSnapshotReads inserted.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
      (probe : SourceRedSeqInsertionProbeRun layout capture source target snapshot inserted probed true)
      (applyOperands : sourceLnfCallOperands probed.heap layout.lnf.tuple = some (layout.lnf.counts,layout.lnf.headers,layout.lnf.types))
      (apply : SourceLnfInsertionCallbackRun (sourceJointCallerCapture layout capture) layout.lnf source target true probed after .returnedNone) : SourceRedSeqInsertionRun layout capture source target before after (.returned true)
  | applyError {registered inserted probed after : OwnedHeap} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
      (register : SourceCallerInsertionRegisterLoop layout [source,target] before registered)
      (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target registered inserted)
      (reads : DfsSnapshotReads inserted.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
      (probe : SourceRedSeqInsertionProbeRun layout capture source target snapshot inserted probed true)
      (applyOperands : sourceLnfCallOperands probed.heap layout.lnf.tuple = some (layout.lnf.counts,layout.lnf.headers,layout.lnf.types))
      (apply : SourceLnfInsertionCallbackRun (sourceJointCallerCapture layout capture) layout.lnf source target true probed after .irreducibleError) : SourceRedSeqInsertionRun layout capture source target before after .irreducibleError
  | falsePositive {registered inserted probed restored after : OwnedHeap} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload} {childTemporary intervalTemporary diagnostic : Nat}
      (register : SourceCallerInsertionRegisterLoop layout [source,target] before registered)
      (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target registered inserted)
      (reads : DfsSnapshotReads inserted.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
      (probe : SourceRedSeqInsertionProbeRun layout capture source target snapshot inserted probed false)
      (restore : SourceDfsRestoreRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse snapshot childTemporary intervalTemporary probed restored)
      (crosscheck : SourceCrosscheckInsertionRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse layout.successors layout.predecessors source target restored after (.falsePositive source target diagnostic)) : SourceRedSeqInsertionRun layout capture source target before after (.falsePositive diagnostic)

theorem sourceRedSeqInsertionRun_memory {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture} {source target : Int} {outcome : SourceRedSeqInsertionOutcome}
    (memory : SourceJointCallerMemory before layout) (run : SourceRedSeqInsertionRun layout capture source target before after outcome) : SourceJointCallerMemory after layout := by
  cases run with
  | rejected register insert rollback cleanup =>
    have registered := sourceCallerInsertionRegisterLoop_memory memory register
    have inserted := sourceJointCallerMemory_edge registered insert
    have withdrawn := (sourceRedSeqInsertionRollbackRun_result inserted rollback).1
    exact sourceCallerInsertionCleanupLoop_memory withdrawn cleanup
  | accepted register insert reads probe applyOperands apply =>
    have registered := sourceCallerInsertionRegisterLoop_memory memory register
    have inserted := sourceJointCallerMemory_edge registered insert
    have probed := (sourceRedSeqInsertionProbeRun_result inserted reads probe).1
    exact sourceJointCallerMemory_insertion probed apply
  | applyError register insert reads probe applyOperands apply =>
    have registered := sourceCallerInsertionRegisterLoop_memory memory register
    have inserted := sourceJointCallerMemory_edge registered insert
    have probed := (sourceRedSeqInsertionProbeRun_result inserted reads probe).1
    exact sourceJointCallerMemory_insertion probed apply
  | falsePositive register insert reads probe restore crosscheck =>
    have registered := sourceCallerInsertionRegisterLoop_memory memory register
    have inserted := sourceJointCallerMemory_edge registered insert
    have restored := sourceRedSeqInsertionProbeRestore_data inserted reads probe restore
    exact (sourceJointCallerMemory_insertionCrosscheck restored.1 restored.2.1 crosscheck).1

theorem sourceRedSeqInsertionRun_rejectedTrace {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture} {source target : Int} {outcome : SourceRedSeqInsertionOutcome}
    (run : SourceRedSeqInsertionRun layout capture source target before after outcome) (rejected : outcome = .returned false) :
    ∃ registered inserted withdrawn data,
      SourceCallerInsertionRegisterLoop layout [source,target] before registered ∧
      SourceCallerEdgeRun .add layout.successors layout.predecessors source target registered inserted ∧
      SourceRedSeqInsertionRollbackRun layout capture source target data inserted withdrawn ∧
      SourceCallerInsertionCleanupLoop layout [source,target] withdrawn after := by
  cases run with
  | rejected register insert rollback cleanup => exact ⟨_,_,_,_,register,insert,rollback,cleanup⟩
  | accepted => cases rejected
  | applyError => cases rejected
  | falsePositive => cases rejected

theorem sourceRedSeqInsertionRun_rejectedSavedData {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture} {source target : Int} {outcome : SourceRedSeqInsertionOutcome}
    (memory : SourceJointCallerMemory before layout) (run : SourceRedSeqInsertionRun layout capture source target before after outcome) (rejected : outcome = .returned false) :
    ∃ inserted withdrawn data, DfsSnapshotReads withdrawn.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧
      withdrawn.heap layout.dfs.tree = inserted.heap layout.dfs.tree ∧ SourceLnfStateFrame inserted withdrawn layout.lnf ∧
      SourceCallerInsertionCleanupLoop layout [source,target] withdrawn after := by
  obtain ⟨registered,inserted,withdrawn,data,register,insert,rollback,cleanup⟩ := sourceRedSeqInsertionRun_rejectedTrace run rejected
  have current := sourceJointCallerMemory_edge (sourceCallerInsertionRegisterLoop_memory memory register) insert
  have restored := sourceRedSeqInsertionRollbackRun_result current rollback
  exact ⟨inserted,withdrawn,data,restored.2.1,restored.2.2.1,restored.2.2.2,cleanup⟩

inductive SourceJointCallerWholeInsertionHistory (layout : SourceRedSeqStateLayout) : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceJointCallerWholeInsertionHistory layout state state
  | prior {before middle after : OwnedHeap}
      (head : SourceJointCallerInsertionHistory layout before middle)
      (tail : SourceJointCallerWholeInsertionHistory layout middle after) : SourceJointCallerWholeInsertionHistory layout before after
  | insertion {before middle after : OwnedHeap} {capture : SourceLnfClosureCapture} {source target : Int} {outcome : SourceRedSeqInsertionOutcome}
      (head : SourceRedSeqInsertionRun layout capture source target before middle outcome)
      (tail : SourceJointCallerWholeInsertionHistory layout middle after) : SourceJointCallerWholeInsertionHistory layout before after

theorem sourceJointCallerWholeInsertionHistory_memory {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (memory : SourceJointCallerMemory before layout) (run : SourceJointCallerWholeInsertionHistory layout before after) : SourceJointCallerMemory after layout := by
  induction run with
  | done => exact memory
  | prior head tail ih => exact ih (sourceJointCallerInsertionHistory_memory memory head)
  | insertion head tail ih => exact ih (sourceRedSeqInsertionRun_memory memory head)

theorem sourceJointCallerConstructorWholeInsertion_current {origin initialized before : OwnedHeap} {layout : SourceRedSeqStateLayout} {root : Int}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout root origin initialized)
    (updates : SourceJointCallerWholeInsertionHistory layout initialized before) : SourceJointCallerMemory before layout :=
  sourceJointCallerWholeInsertionHistory_memory (sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init)) updates

end LNF.Reducible.DfsD3
