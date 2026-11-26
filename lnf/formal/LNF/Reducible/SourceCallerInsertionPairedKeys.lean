module

public import LNF.Reducible.SourceCallerPairedKeyFrames

public section

/-! Paired key domains through COMPLETE insertion control, including actual
    rejecting cleanup and separate accepted probe/apply/error/diagnostic runs. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRedSeqInsertionRun_pairedKeys {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {source target : Int} {outcome : SourceRedSeqInsertionOutcome}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (paired : SourceCallerPairedKeys before layout)
    (run : SourceRedSeqInsertionRun layout capture source target before after outcome) : SourceCallerPairedKeys after layout := by
  cases run with
  | @rejected registered inserted withdrawn final data register insert rollback cleanup =>
    have registeredMemory := sourceCallerInsertionRegisterLoop_memory memory register
    have registeredPaired := sourceCallerInsertionRegisterLoop_pairedKeys memory different paired register
    have insertedMemory := sourceJointCallerMemory_edge registeredMemory insert
    have insertedPaired := sourceCallerEdgeRun_pairedKeys registeredMemory registeredPaired insert
    have dictionaries := sourceRedSeqInsertionRollbackRun_graphDictionaries insertedMemory rollback
    have withdrawnPaired : SourceCallerPairedKeys withdrawn layout := by
      intro key
      simpa only [sourceGraphKeyContains,dictionaries.1,dictionaries.2] using insertedPaired key
    have withdrawnMemory := (sourceRedSeqInsertionRollbackRun_result insertedMemory rollback).1
    exact sourceCallerInsertionCleanupLoop_pairedKeys withdrawnMemory different withdrawnPaired cleanup
  | accepted register insert reads probe applyOperands apply =>
    have registeredMemory := sourceCallerInsertionRegisterLoop_memory memory register
    have registeredPaired := sourceCallerInsertionRegisterLoop_pairedKeys memory different paired register
    have insertedMemory := sourceJointCallerMemory_edge registeredMemory insert
    have insertedPaired := sourceCallerEdgeRun_pairedKeys registeredMemory registeredPaired insert
    have probed := sourceRedSeqInsertionProbeRun_result insertedMemory reads probe
    have probedPaired := graphPayloadFrame_callerPairedKeys insertedMemory insertedPaired probed.2.2.2.1
    have result := sourceLnfInsertionCallbackRun_result probed.1.storage probed.1.lnf apply
    exact graphPayloadFrame_callerPairedKeys probed.1 probedPaired (sourceLnfOutsideFrame_graphPayload result.2.2)
  | applyError register insert reads probe applyOperands apply =>
    have registeredMemory := sourceCallerInsertionRegisterLoop_memory memory register
    have registeredPaired := sourceCallerInsertionRegisterLoop_pairedKeys memory different paired register
    have insertedMemory := sourceJointCallerMemory_edge registeredMemory insert
    have insertedPaired := sourceCallerEdgeRun_pairedKeys registeredMemory registeredPaired insert
    have probed := sourceRedSeqInsertionProbeRun_result insertedMemory reads probe
    have probedPaired := graphPayloadFrame_callerPairedKeys insertedMemory insertedPaired probed.2.2.2.1
    have result := sourceLnfInsertionCallbackRun_result probed.1.storage probed.1.lnf apply
    exact graphPayloadFrame_callerPairedKeys probed.1 probedPaired (sourceLnfOutsideFrame_graphPayload result.2.2)
  | falsePositive register insert reads probe restore crosscheck =>
    have registeredMemory := sourceCallerInsertionRegisterLoop_memory memory register
    have registeredPaired := sourceCallerInsertionRegisterLoop_pairedKeys memory different paired register
    have insertedMemory := sourceJointCallerMemory_edge registeredMemory insert
    have insertedPaired := sourceCallerEdgeRun_pairedKeys registeredMemory registeredPaired insert
    have restored := sourceRedSeqInsertionProbeRestore_data insertedMemory reads probe restore
    have restoredPaired := graphPayloadFrame_callerPairedKeys insertedMemory insertedPaired restored.2.2.2.1
    have checked := sourceCrosscheckInsertionRun_data restored.1.storage restored.2.1 crosscheck
    exact graphPayloadFrame_callerPairedKeys restored.1 restoredPaired checked.2.2.1

end LNF.Reducible.DfsD3
