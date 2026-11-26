module

public import LNF.Reducible.SourceCallerRoot1KeyFrames

public section

/-! BOTH original root1 graph references survive every actual whole insertion
    outcome: returned True/False, apply irreducible error, false-positive diagnostic.
    Probe/apply are separate source runs; only their derived graph frames compose. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRedSeqInsertionRun_root1Reads {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {source target : Int} {outcome : SourceRedSeqInsertionOutcome} {successor predecessor : Nat}
    (memory : SourceJointCallerMemory before layout) (differentDictionaries : layout.successors ≠ layout.predecessors)
    (succRead : readSubscript before.heap (.reference layout.successors) (.integer 1) = some (.reference successor))
    (predRead : readSubscript before.heap (.reference layout.predecessors) (.integer 1) = some (.reference predecessor))
    (run : SourceRedSeqInsertionRun layout capture source target before after outcome) :
    readSubscript after.heap (.reference layout.successors) (.integer 1) = some (.reference successor) ∧
    readSubscript after.heap (.reference layout.predecessors) (.integer 1) = some (.reference predecessor) := by
  cases run with
  | @rejected registered inserted withdrawn final data register insert rollback cleanup =>
    have registeredMemory := sourceCallerInsertionRegisterLoop_memory memory register
    have registeredReads := sourceCallerInsertionRegisterLoop_root1Reads memory differentDictionaries succRead predRead register
    have insertedMemory := sourceJointCallerMemory_edge registeredMemory insert
    have insertedReads := sourceCallerEdgeRun_keyReads registeredMemory registeredReads.1 registeredReads.2 insert
    have dictionaries := sourceRedSeqInsertionRollbackRun_graphDictionaries insertedMemory rollback
    have withdrawnReads : readSubscript withdrawn.heap (.reference layout.successors) (.integer 1) = some (.reference successor) ∧
        readSubscript withdrawn.heap (.reference layout.predecessors) (.integer 1) = some (.reference predecessor) :=
      ⟨by simpa only [readSubscript,dictionaries.1] using insertedReads.1,
       by simpa only [readSubscript,dictionaries.2] using insertedReads.2⟩
    have withdrawnMemory := (sourceRedSeqInsertionRollbackRun_result insertedMemory rollback).1
    exact sourceCallerInsertionCleanupLoop_root1Reads withdrawnMemory differentDictionaries withdrawnReads.1 withdrawnReads.2 cleanup
  | accepted register insert reads probe applyOperands apply =>
    have registeredMemory := sourceCallerInsertionRegisterLoop_memory memory register
    have registeredReads := sourceCallerInsertionRegisterLoop_root1Reads memory differentDictionaries succRead predRead register
    have insertedMemory := sourceJointCallerMemory_edge registeredMemory insert
    have insertedReads := sourceCallerEdgeRun_keyReads registeredMemory registeredReads.1 registeredReads.2 insert
    have probed := sourceRedSeqInsertionProbeRun_result insertedMemory reads probe
    have probedReads := graphPayloadFrame_callerKeyReads insertedMemory insertedReads.1 insertedReads.2 probed.2.2.2.1
    have result := sourceLnfInsertionCallbackRun_result probed.1.storage probed.1.lnf apply
    exact graphPayloadFrame_callerKeyReads probed.1 probedReads.1 probedReads.2 (sourceLnfOutsideFrame_graphPayload result.2.2)
  | applyError register insert reads probe applyOperands apply =>
    have registeredMemory := sourceCallerInsertionRegisterLoop_memory memory register
    have registeredReads := sourceCallerInsertionRegisterLoop_root1Reads memory differentDictionaries succRead predRead register
    have insertedMemory := sourceJointCallerMemory_edge registeredMemory insert
    have insertedReads := sourceCallerEdgeRun_keyReads registeredMemory registeredReads.1 registeredReads.2 insert
    have probed := sourceRedSeqInsertionProbeRun_result insertedMemory reads probe
    have probedReads := graphPayloadFrame_callerKeyReads insertedMemory insertedReads.1 insertedReads.2 probed.2.2.2.1
    have result := sourceLnfInsertionCallbackRun_result probed.1.storage probed.1.lnf apply
    exact graphPayloadFrame_callerKeyReads probed.1 probedReads.1 probedReads.2 (sourceLnfOutsideFrame_graphPayload result.2.2)
  | falsePositive register insert reads probe restore crosscheck =>
    have registeredMemory := sourceCallerInsertionRegisterLoop_memory memory register
    have registeredReads := sourceCallerInsertionRegisterLoop_root1Reads memory differentDictionaries succRead predRead register
    have insertedMemory := sourceJointCallerMemory_edge registeredMemory insert
    have insertedReads := sourceCallerEdgeRun_keyReads registeredMemory registeredReads.1 registeredReads.2 insert
    have restored := sourceRedSeqInsertionProbeRestore_data insertedMemory reads probe restore
    have restoredReads := graphPayloadFrame_callerKeyReads insertedMemory insertedReads.1 insertedReads.2 restored.2.2.2.1
    have checked := sourceCrosscheckInsertionRun_data restored.1.storage restored.2.1 crosscheck
    exact graphPayloadFrame_callerKeyReads restored.1 restoredReads.1 restoredReads.2 checked.2.2.1

end LNF.Reducible.DfsD3
