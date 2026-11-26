module

public import LNF.Reducible.SourceCallerMixedEndpointTransport

public section

/-! Whole actual returned-False mixed callers derive source-selected fresh
    body and both CURRENT cleanup choices from ordinary ORIGINAL graph data. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRedSeqInsertionRun_existingFreshBody {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {source target : Int} {outcome : SourceRedSeqInsertionOutcome}
    {successors : Int → Option Value} {successorOrder : List Int} {oldSuccessor : Nat}
    (memory : SourceJointCallerMemory before layout) (differentDictionaries : layout.successors ≠ layout.predecessors)
    (succTyped : before.heap layout.successors = some (.dictionary successors successorOrder))
    (sourceRead : readSubscript before.heap (.reference layout.successors) (.integer source) = some (.reference oldSuccessor))
    (targetAbsent : successors target = none) (rootPresent : successors 1 ≠ none)
    (incoming : source = 1 ∨ ∃ cell witness, readSubscript before.heap (.reference layout.predecessors) (.integer source) = some (.reference cell) ∧ nativeIntSetContains before.heap (.reference cell) witness = some true)
    (closed : ∀ member, nativeIntSetContains before.heap (.reference oldSuccessor) member = some true → sourceGraphKeyContains before.heap layout.successors member = some true)
    (run : SourceRedSeqInsertionRun layout capture source target before after outcome) (rejected : outcome = .returned false) :
    ∃ registered inserted withdrawn saved,
      SourceCallerInsertionRegisterRun layout target before registered ∧
      SourceCallerEdgeRun .add layout.successors layout.predecessors source target registered inserted ∧
      SourceRedSeqInsertionRollbackRun layout capture source target saved inserted withdrawn ∧
      SourceCallerInsertionCleanupRun layout target withdrawn after ∧
      (∀ cell, before.owners cell = some graphSuccessorRole → nativeSetMembers after.heap cell = nativeSetMembers before.heap cell) := by
  have targetFalse : sourceGraphKeyContains before.heap layout.successors target = some false := by simp [sourceGraphKeyContains,succTyped,targetAbsent]
  have sourceTrue := sourceGraphKeyContains_reference memory.storage.successors.typed sourceRead
  have different : source ≠ target := by intro same; rw [same,targetFalse] at sourceTrue; cases sourceTrue
  obtain ⟨registered,inserted,withdrawn,saved,register,insert,rollback,cleanup⟩ := sourceRedSeqInsertionRun_rejectedTrace run rejected
  have registerBody := sourceCallerInsertionRegisterLoop_existingThenFresh sourceTrue targetFalse register
  obtain ⟨s,p,sRead,pRead,sEmpty,pEmpty,sOwned,pOwned⟩ := sourceCallerInsertionRegisterRun_freshSets memory differentDictionaries registerBody
  have registeredMemory := sourceCallerInsertionRegisterRun_memory memory registerBody
  have queries := sourceCallerInsertionRegisterRun_otherKeys memory differentDictionaries different registerBody
  have registeredSourceRead := queries.1.trans sourceRead
  obtain ⟨actual,values,reference,owned,typed⟩ := memory.storage.successors.cells source (.reference oldSuccessor) sourceRead
  have same : oldSuccessor = actual := Value.reference.inj reference
  rw [← same] at owned typed
  have oldAbsent := nativeGraphSet_absentClosedKey typed targetFalse closed
  have oldFrame := sourceCallerInsertionRegisterRun_oldSets memory registerBody oldSuccessor graphSuccessorRole owned rfl
  have sourceAbsent : nativeIntSetContains registered.heap (.reference oldSuccessor) target = some false := by simpa only [nativeIntSetContains,oldFrame.1] using oldAbsent
  have targetNoEdge : nativeIntSetContains registered.heap (.reference p) source = some false := by simp [nativeIntSetContains,pEmpty]
  have sRecovered := sourceRedSeqInsertionRollbackRun_emptyGraphSet registeredMemory registeredSourceRead pRead sourceAbsent targetNoEdge sOwned sEmpty insert rollback
  have pRecovered := sourceRedSeqInsertionRollbackRun_emptyGraphSet registeredMemory registeredSourceRead pRead sourceAbsent targetNoEdge pOwned pEmpty insert rollback
  have peer := sourceCallerRegisterRollback_existingReads memory differentDictionaries different sourceRead incoming registerBody
    registeredSourceRead pRead sourceAbsent targetNoEdge insert rollback
  have reads := sourceCallerEdgeRun_beforeDfsReads (sourceRedSeqInsertionRollbackRun_beforeReads rollback) insert
  have restored := sourceRedSeqInsertionRollbackRun_beforeEdgeData registeredMemory reads insert rollback
  have currentS : readSubscript withdrawn.heap (.reference layout.successors) (.integer target) = some (.reference s) := by simpa only [readSubscript,restored.2.2.2.2.1] using sRead
  have currentP : readSubscript withdrawn.heap (.reference layout.predecessors) (.integer target) = some (.reference p) := by simpa only [readSubscript,restored.2.2.2.2.2] using pRead
  have firstGuard := sourceCallerInsertionCleanupGuard_existingReads restored.1.storage.successors.typed peer.1 peer.2
  have notRoot : target ≠ 1 := by intro same; subst target; exact rootPresent targetAbsent
  have secondGuard := sourceCallerInsertionCleanupGuard_empty notRoot (sourceGraphKeyContains_reference restored.1.storage.successors.typed currentS) currentS currentP sRecovered pRecovered
  have members := sourceRedSeqInsertionRun_rejectedOldGraphMembership memory register registeredSourceRead pRead sourceAbsent targetNoEdge insert rollback cleanup
  cases cleanup with
  | remove guard head tail => rw [firstGuard] at guard; cases guard
  | skip guard tail =>
    cases tail with
    | skip guard tail => rw [secondGuard] at guard; cases guard
    | remove guard head tail => cases tail; exact ⟨registered,inserted,withdrawn,saved,registerBody,insert,rollback,head,members⟩

theorem sourceRedSeqInsertionRun_freshExistingBody {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {source target : Int} {outcome : SourceRedSeqInsertionOutcome}
    {successors predecessors : Int → Option Value} {successorOrder predecessorOrder : List Int} {peerSuccessor oldPredecessor : Nat}
    (memory : SourceJointCallerMemory before layout) (differentDictionaries : layout.successors ≠ layout.predecessors)
    (succTyped : before.heap layout.successors = some (.dictionary successors successorOrder))
    (predTyped : before.heap layout.predecessors = some (.dictionary predecessors predecessorOrder))
    (sourceAbsent : successors source = none) (sourcePredAbsent : predecessors source = none) (rootPresent : successors 1 ≠ none)
    (peerRead : readSubscript before.heap (.reference layout.successors) (.integer target) = some (.reference peerSuccessor))
    (targetRead : readSubscript before.heap (.reference layout.predecessors) (.integer target) = some (.reference oldPredecessor))
    (incoming : target = 1 ∨ ∃ cell witness, readSubscript before.heap (.reference layout.predecessors) (.integer target) = some (.reference cell) ∧ nativeIntSetContains before.heap (.reference cell) witness = some true)
    (closed : ∀ member, nativeIntSetContains before.heap (.reference oldPredecessor) member = some true → sourceGraphKeyContains before.heap layout.successors member = some true)
    (run : SourceRedSeqInsertionRun layout capture source target before after outcome) (rejected : outcome = .returned false) :
    ∃ registered inserted withdrawn saved,
      SourceCallerInsertionRegisterRun layout source before registered ∧
      SourceCallerEdgeRun .add layout.successors layout.predecessors source target registered inserted ∧
      SourceRedSeqInsertionRollbackRun layout capture source target saved inserted withdrawn ∧
      SourceCallerInsertionCleanupRun layout source withdrawn after ∧
      (∀ cell, before.owners cell = some graphSuccessorRole → nativeSetMembers after.heap cell = nativeSetMembers before.heap cell) := by
  have targetPresent : successors target = some (.reference peerSuccessor) := by simpa [readSubscript,succTyped] using peerRead
  have different : source ≠ target := by intro same; rw [same,targetPresent] at sourceAbsent; cases sourceAbsent
  have sourceFalse : sourceGraphKeyContains before.heap layout.successors source = some false := by simp [sourceGraphKeyContains,succTyped,sourceAbsent]
  obtain ⟨registered,inserted,withdrawn,saved,register,insert,rollback,cleanup⟩ := sourceRedSeqInsertionRun_rejectedTrace run rejected
  have registerBody := sourceCallerInsertionRegisterLoop_freshThenExisting memory differentDictionaries succTyped predTyped sourceAbsent sourcePredAbsent targetPresent register
  obtain ⟨s,p,sRead,pRead,sEmpty,pEmpty,sOwned,pOwned⟩ := sourceCallerInsertionRegisterRun_freshSets memory differentDictionaries registerBody
  have registeredMemory := sourceCallerInsertionRegisterRun_memory memory registerBody
  have queries := sourceCallerInsertionRegisterRun_otherKeys memory differentDictionaries (Ne.symm different) registerBody
  have registeredTargetRead := queries.2.trans targetRead
  obtain ⟨actual,values,reference,owned,typed⟩ := memory.storage.predecessors.cells target (.reference oldPredecessor) targetRead
  have same : oldPredecessor = actual := Value.reference.inj reference
  rw [← same] at owned typed
  have oldAbsent := nativeGraphSet_absentClosedKey typed sourceFalse closed
  have oldFrame := sourceCallerInsertionRegisterRun_oldSets memory registerBody oldPredecessor graphSuccessorRole owned rfl
  have targetAbsent : nativeIntSetContains registered.heap (.reference oldPredecessor) source = some false := by simpa only [nativeIntSetContains,oldFrame.1] using oldAbsent
  have sourceNoEdge : nativeIntSetContains registered.heap (.reference s) target = some false := by simp [nativeIntSetContains,sEmpty]
  have sRecovered := sourceRedSeqInsertionRollbackRun_emptyGraphSet registeredMemory sRead registeredTargetRead sourceNoEdge targetAbsent sOwned sEmpty insert rollback
  have pRecovered := sourceRedSeqInsertionRollbackRun_emptyGraphSet registeredMemory sRead registeredTargetRead sourceNoEdge targetAbsent pOwned pEmpty insert rollback
  have peer := sourceCallerRegisterRollback_existingReads memory differentDictionaries (Ne.symm different) peerRead incoming registerBody
    sRead registeredTargetRead sourceNoEdge targetAbsent insert rollback
  have reads := sourceCallerEdgeRun_beforeDfsReads (sourceRedSeqInsertionRollbackRun_beforeReads rollback) insert
  have restored := sourceRedSeqInsertionRollbackRun_beforeEdgeData registeredMemory reads insert rollback
  have currentS : readSubscript withdrawn.heap (.reference layout.successors) (.integer source) = some (.reference s) := by simpa only [readSubscript,restored.2.2.2.2.1] using sRead
  have currentP : readSubscript withdrawn.heap (.reference layout.predecessors) (.integer source) = some (.reference p) := by simpa only [readSubscript,restored.2.2.2.2.2] using pRead
  have notRoot : source ≠ 1 := by intro same; subst source; exact rootPresent sourceAbsent
  have firstGuard := sourceCallerInsertionCleanupGuard_empty notRoot (sourceGraphKeyContains_reference restored.1.storage.successors.typed currentS) currentS currentP sRecovered pRecovered
  have members := sourceRedSeqInsertionRun_rejectedOldGraphMembership memory register sRead registeredTargetRead sourceNoEdge targetAbsent insert rollback cleanup
  cases cleanup with
  | skip guard tail => rw [firstGuard] at guard; cases guard
  | @remove _ _ _ cleaned _ guard head tail =>
    have cleanedMemory := sourceCallerInsertionCleanupRun_memory restored.1 head
    have afterPeer := sourceCallerInsertionCleanupRun_existingReads restored.1 differentDictionaries (Ne.symm different) peer.1 peer.2 head
    have secondGuard := sourceCallerInsertionCleanupGuard_existingReads cleanedMemory.storage.successors.typed afterPeer.1 afterPeer.2
    cases tail with
    | remove guard second tail => rw [secondGuard] at guard; cases guard
    | skip guard tail => cases tail; exact ⟨registered,inserted,withdrawn,saved,registerBody,insert,rollback,head,members⟩

end LNF.Reducible.DfsD3
