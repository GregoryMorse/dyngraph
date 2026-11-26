module

public import LNF.Reducible.SourceCallerGraphDomainCleanup

public section

/-! Paired integer/reciprocal/closed graph domain through COMPLETE insertion control, including actual
    rejecting cleanup and separate accepted probe/apply/error/diagnostic runs. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRedSeqInsertionRollbackRun_graphDomain {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {source target : Int} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout) (domain : SourceCallerGraphDomain before layout)
    (run : SourceRedSeqInsertionRollbackRun layout capture source target data before after) : SourceCallerGraphDomain after layout := by
  obtain ⟨checked,frame,current,withdraw⟩ := sourceRedSeqInsertionRollbackRun_graphPrefix memory run
  exact sourceCallerEdgeRun_graphDomain current (graphPayloadFrame_callerGraphDomain memory domain frame) withdraw

theorem sourceRedSeqInsertionRun_graphDomain {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {source target : Int} {outcome : SourceRedSeqInsertionOutcome}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (domain : SourceCallerGraphDomain before layout)
    (run : SourceRedSeqInsertionRun layout capture source target before after outcome) : SourceCallerGraphDomain after layout := by
  cases run with
  | @rejected registered inserted withdrawn final data register insert rollback cleanup =>
    have registeredMemory := sourceCallerInsertionRegisterLoop_memory memory register
    have registeredDomain := sourceCallerInsertionRegisterLoop_graphDomain memory different domain register
    have insertedMemory := sourceJointCallerMemory_edge registeredMemory insert
    have insertedDomain := sourceCallerEdgeRun_graphDomain registeredMemory registeredDomain insert
    have withdrawnDomain := sourceRedSeqInsertionRollbackRun_graphDomain insertedMemory insertedDomain rollback
    have withdrawnMemory := (sourceRedSeqInsertionRollbackRun_result insertedMemory rollback).1
    exact sourceCallerInsertionCleanupLoop_graphDomain withdrawnMemory different withdrawnDomain cleanup
  | accepted register insert reads probe applyOperands apply =>
    have registeredMemory := sourceCallerInsertionRegisterLoop_memory memory register
    have registeredDomain := sourceCallerInsertionRegisterLoop_graphDomain memory different domain register
    have insertedMemory := sourceJointCallerMemory_edge registeredMemory insert
    have insertedDomain := sourceCallerEdgeRun_graphDomain registeredMemory registeredDomain insert
    have probed := sourceRedSeqInsertionProbeRun_result insertedMemory reads probe
    have probedDomain := graphPayloadFrame_callerGraphDomain insertedMemory insertedDomain probed.2.2.2.1
    have result := sourceLnfInsertionCallbackRun_result probed.1.storage probed.1.lnf apply
    exact graphPayloadFrame_callerGraphDomain probed.1 probedDomain (sourceLnfOutsideFrame_graphPayload result.2.2)
  | applyError register insert reads probe applyOperands apply =>
    have registeredMemory := sourceCallerInsertionRegisterLoop_memory memory register
    have registeredDomain := sourceCallerInsertionRegisterLoop_graphDomain memory different domain register
    have insertedMemory := sourceJointCallerMemory_edge registeredMemory insert
    have insertedDomain := sourceCallerEdgeRun_graphDomain registeredMemory registeredDomain insert
    have probed := sourceRedSeqInsertionProbeRun_result insertedMemory reads probe
    have probedDomain := graphPayloadFrame_callerGraphDomain insertedMemory insertedDomain probed.2.2.2.1
    have result := sourceLnfInsertionCallbackRun_result probed.1.storage probed.1.lnf apply
    exact graphPayloadFrame_callerGraphDomain probed.1 probedDomain (sourceLnfOutsideFrame_graphPayload result.2.2)
  | falsePositive register insert reads probe restore crosscheck =>
    have registeredMemory := sourceCallerInsertionRegisterLoop_memory memory register
    have registeredDomain := sourceCallerInsertionRegisterLoop_graphDomain memory different domain register
    have insertedMemory := sourceJointCallerMemory_edge registeredMemory insert
    have insertedDomain := sourceCallerEdgeRun_graphDomain registeredMemory registeredDomain insert
    have restored := sourceRedSeqInsertionProbeRestore_data insertedMemory reads probe restore
    have restoredDomain := graphPayloadFrame_callerGraphDomain insertedMemory insertedDomain restored.2.2.2.1
    have checked := sourceCrosscheckInsertionRun_data restored.1.storage restored.2.1 crosscheck
    exact graphPayloadFrame_callerGraphDomain restored.1 restoredDomain checked.2.2.1

end LNF.Reducible.DfsD3
