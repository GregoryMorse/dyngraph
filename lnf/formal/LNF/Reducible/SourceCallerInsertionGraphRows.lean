module

public import LNF.Reducible.SourceCallerGraphRowFrames

public section

/-! Graph row uniqueness through COMPLETE insertion control, including actual
    rejecting cleanup and separate accepted probe/apply/error/diagnostic runs. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRedSeqInsertionRun_graphRowsUnique {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {source target : Int} {outcome : SourceRedSeqInsertionOutcome}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (unique : SourceCallerGraphRowsUnique before layout)
    (run : SourceRedSeqInsertionRun layout capture source target before after outcome) : SourceCallerGraphRowsUnique after layout := by
  cases run with
  | @rejected registered inserted withdrawn final data register insert rollback cleanup =>
    have registeredMemory := sourceCallerInsertionRegisterLoop_memory memory register
    have registeredUnique := sourceCallerInsertionRegisterLoop_graphRowsUnique memory different unique register
    have insertedMemory := sourceJointCallerMemory_edge registeredMemory insert
    have insertedUnique := sourceCallerEdgeRun_graphRowsUnique registeredMemory registeredUnique insert
    have dictionaries := sourceRedSeqInsertionRollbackRun_graphDictionaries insertedMemory rollback
    have withdrawnUnique : SourceCallerGraphRowsUnique withdrawn layout := by
      exact sourceCallerGraphRowsUnique_restrict insertedUnique
        (by intro key cell read; simpa only [readSubscript,dictionaries.1] using read)
        (by intro key cell read; simpa only [readSubscript,dictionaries.2] using read)
    have withdrawnMemory := (sourceRedSeqInsertionRollbackRun_result insertedMemory rollback).1
    exact sourceCallerInsertionCleanupLoop_graphRowsUnique withdrawnMemory different withdrawnUnique cleanup
  | accepted register insert reads probe applyOperands apply =>
    have registeredMemory := sourceCallerInsertionRegisterLoop_memory memory register
    have registeredUnique := sourceCallerInsertionRegisterLoop_graphRowsUnique memory different unique register
    have insertedMemory := sourceJointCallerMemory_edge registeredMemory insert
    have insertedUnique := sourceCallerEdgeRun_graphRowsUnique registeredMemory registeredUnique insert
    have probed := sourceRedSeqInsertionProbeRun_result insertedMemory reads probe
    have probedUnique := graphPayloadFrame_callerGraphRowsUnique insertedMemory insertedUnique probed.2.2.2.1
    have result := sourceLnfInsertionCallbackRun_result probed.1.storage probed.1.lnf apply
    exact graphPayloadFrame_callerGraphRowsUnique probed.1 probedUnique (sourceLnfOutsideFrame_graphPayload result.2.2)
  | applyError register insert reads probe applyOperands apply =>
    have registeredMemory := sourceCallerInsertionRegisterLoop_memory memory register
    have registeredUnique := sourceCallerInsertionRegisterLoop_graphRowsUnique memory different unique register
    have insertedMemory := sourceJointCallerMemory_edge registeredMemory insert
    have insertedUnique := sourceCallerEdgeRun_graphRowsUnique registeredMemory registeredUnique insert
    have probed := sourceRedSeqInsertionProbeRun_result insertedMemory reads probe
    have probedUnique := graphPayloadFrame_callerGraphRowsUnique insertedMemory insertedUnique probed.2.2.2.1
    have result := sourceLnfInsertionCallbackRun_result probed.1.storage probed.1.lnf apply
    exact graphPayloadFrame_callerGraphRowsUnique probed.1 probedUnique (sourceLnfOutsideFrame_graphPayload result.2.2)
  | falsePositive register insert reads probe restore crosscheck =>
    have registeredMemory := sourceCallerInsertionRegisterLoop_memory memory register
    have registeredUnique := sourceCallerInsertionRegisterLoop_graphRowsUnique memory different unique register
    have insertedMemory := sourceJointCallerMemory_edge registeredMemory insert
    have insertedUnique := sourceCallerEdgeRun_graphRowsUnique registeredMemory registeredUnique insert
    have restored := sourceRedSeqInsertionProbeRestore_data insertedMemory reads probe restore
    have restoredUnique := graphPayloadFrame_callerGraphRowsUnique insertedMemory insertedUnique restored.2.2.2.1
    have checked := sourceCrosscheckInsertionRun_data restored.1.storage restored.2.1 crosscheck
    exact graphPayloadFrame_callerGraphRowsUnique restored.1 restoredUnique checked.2.2.1

end LNF.Reducible.DfsD3
