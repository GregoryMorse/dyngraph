module

public import LNF.Reducible.SourceCallerOuterFreshTrace

public section

/-! Whole returned-False actual caller selects two fresh bodies or one repeated
    body. Registration outputs and actual rollback derive every cleanup guard. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRedSeqInsertionRun_twoFreshBodies {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {source target : Int} {outcome : SourceRedSeqInsertionOutcome}
    {successors predecessors : Int → Option Value} {successorOrder predecessorOrder : List Int}
    (memory : SourceJointCallerMemory before layout) (differentDictionaries : layout.successors ≠ layout.predecessors) (different : source ≠ target)
    (succTyped : before.heap layout.successors = some (.dictionary successors successorOrder))
    (predTyped : before.heap layout.predecessors = some (.dictionary predecessors predecessorOrder))
    (sourceAbsent : successors source = none) (targetAbsent : successors target = none) (sourcePredAbsent : predecessors source = none)
    (rootPresent : successors 1 ≠ none)
    (run : SourceRedSeqInsertionRun layout capture source target before after outcome) (rejected : outcome = .returned false) :
    ∃ first registered inserted withdrawn cleaned saved,
      SourceCallerInsertionRegisterRun layout source before first ∧ SourceCallerInsertionRegisterRun layout target first registered ∧
      SourceCallerEdgeRun .add layout.successors layout.predecessors source target registered inserted ∧
      SourceRedSeqInsertionRollbackRun layout capture source target saved inserted withdrawn ∧
      SourceCallerInsertionCleanupRun layout source withdrawn cleaned ∧ SourceCallerInsertionCleanupRun layout target cleaned after ∧
      (∀ cell, before.owners cell = some graphSuccessorRole → nativeSetMembers after.heap cell = nativeSetMembers before.heap cell) := by
  obtain ⟨registered,inserted,withdrawn,saved,register,insert,rollback,cleanup⟩ := sourceRedSeqInsertionRun_rejectedTrace run rejected
  obtain ⟨first,firstRun,secondRun⟩ := sourceCallerInsertionRegisterLoop_twoFresh memory differentDictionaries different succTyped predTyped sourceAbsent targetAbsent sourcePredAbsent register
  obtain ⟨sA,pA,sB,pB,sReadA,pReadA,sReadB,pReadB,sEmptyA,pEmptyA,sEmptyB,pEmptyB,sOwnedA,pOwnedA,sOwnedB,pOwnedB⟩ :=
    sourceCallerInsertionRegisterTwoRuns_freshSets memory differentDictionaries different firstRun secondRun
  have registeredMemory := sourceCallerInsertionRegisterLoop_memory memory register
  have sourceNoEdge : nativeIntSetContains registered.heap (.reference sA) target = some false := by simp [nativeIntSetContains,sEmptyA]
  have targetNoEdge : nativeIntSetContains registered.heap (.reference pB) source = some false := by simp [nativeIntSetContains,pEmptyB]
  have sRecoveredA := sourceRedSeqInsertionRollbackRun_emptyGraphSet registeredMemory sReadA pReadB sourceNoEdge targetNoEdge sOwnedA sEmptyA insert rollback
  have pRecoveredA := sourceRedSeqInsertionRollbackRun_emptyGraphSet registeredMemory sReadA pReadB sourceNoEdge targetNoEdge pOwnedA pEmptyA insert rollback
  have sRecoveredB := sourceRedSeqInsertionRollbackRun_emptyGraphSet registeredMemory sReadA pReadB sourceNoEdge targetNoEdge sOwnedB sEmptyB insert rollback
  have pRecoveredB := sourceRedSeqInsertionRollbackRun_emptyGraphSet registeredMemory sReadA pReadB sourceNoEdge targetNoEdge pOwnedB pEmptyB insert rollback
  have reads := sourceCallerEdgeRun_beforeDfsReads (sourceRedSeqInsertionRollbackRun_beforeReads rollback) insert
  have restored := sourceRedSeqInsertionRollbackRun_beforeEdgeData registeredMemory reads insert rollback
  have currentSA : readSubscript withdrawn.heap (.reference layout.successors) (.integer source) = some (.reference sA) := by simpa only [readSubscript,restored.2.2.2.2.1] using sReadA
  have currentPA : readSubscript withdrawn.heap (.reference layout.predecessors) (.integer source) = some (.reference pA) := by simpa only [readSubscript,restored.2.2.2.2.2] using pReadA
  have currentSB : readSubscript withdrawn.heap (.reference layout.successors) (.integer target) = some (.reference sB) := by simpa only [readSubscript,restored.2.2.2.2.1] using sReadB
  have currentPB : readSubscript withdrawn.heap (.reference layout.predecessors) (.integer target) = some (.reference pB) := by simpa only [readSubscript,restored.2.2.2.2.2] using pReadB
  have notRootA : source ≠ 1 := by intro same; subst source; exact rootPresent sourceAbsent
  have notRootB : target ≠ 1 := by intro same; subst target; exact rootPresent targetAbsent
  have firstGuard := sourceCallerInsertionCleanupGuard_empty notRootA (sourceGraphKeyContains_reference restored.1.storage.successors.typed currentSA)
    currentSA currentPA sRecoveredA pRecoveredA
  have oldMembers := sourceRedSeqInsertionRun_rejectedOldGraphMembership memory register sReadA pReadB sourceNoEdge targetNoEdge insert rollback cleanup
  cases cleanup with
  | skip guard tail => rw [firstGuard] at guard; cases guard
  | @remove _ _ _ cleaned _ guard head tail =>
    have cleanedMemory := sourceCallerInsertionCleanupRun_memory restored.1 head
    have otherReads := sourceCallerInsertionCleanupRun_otherKeys restored.1 differentDictionaries (Ne.symm different) head
    have nextSB := otherReads.1.trans currentSB
    have nextPB := otherReads.2.trans currentPB
    have owners := sourceRedSeqInsertionRollbackRun_graphSetOwners registeredMemory insert rollback
    have currentOwnedSB := (owners sB sOwnedB).trans sOwnedB
    have currentOwnedPB := (owners pB pOwnedB).trans pOwnedB
    have oldSets := sourceCallerInsertionCleanupRun_oldSets restored.1 head
    have nextEmptySB := (oldSets sB graphSuccessorRole currentOwnedSB rfl).1.trans sRecoveredB
    have nextEmptyPB := (oldSets pB graphSuccessorRole currentOwnedPB rfl).1.trans pRecoveredB
    have secondGuard := sourceCallerInsertionCleanupGuard_empty notRootB (sourceGraphKeyContains_reference cleanedMemory.storage.successors.typed nextSB)
      nextSB nextPB nextEmptySB nextEmptyPB
    cases tail with
    | skip guard tail => rw [secondGuard] at guard; cases guard
    | remove guard second tail =>
      cases tail
      exact ⟨first,registered,inserted,withdrawn,cleaned,saved,firstRun,secondRun,insert,rollback,head,second,oldMembers⟩

theorem sourceRedSeqInsertionRun_repeatedFreshBody {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {node : Int} {outcome : SourceRedSeqInsertionOutcome}
    {successors predecessors : Int → Option Value} {successorOrder predecessorOrder : List Int}
    (memory : SourceJointCallerMemory before layout) (differentDictionaries : layout.successors ≠ layout.predecessors)
    (succTyped : before.heap layout.successors = some (.dictionary successors successorOrder))
    (predTyped : before.heap layout.predecessors = some (.dictionary predecessors predecessorOrder))
    (absent : successors node = none) (predAbsent : predecessors node = none) (rootPresent : successors 1 ≠ none)
    (run : SourceRedSeqInsertionRun layout capture node node before after outcome) (rejected : outcome = .returned false) :
    ∃ registered inserted withdrawn saved,
      SourceCallerInsertionRegisterRun layout node before registered ∧
      SourceCallerEdgeRun .add layout.successors layout.predecessors node node registered inserted ∧
      SourceRedSeqInsertionRollbackRun layout capture node node saved inserted withdrawn ∧
      SourceCallerInsertionCleanupRun layout node withdrawn after ∧
      (∀ cell, before.owners cell = some graphSuccessorRole → nativeSetMembers after.heap cell = nativeSetMembers before.heap cell) := by
  obtain ⟨registered,inserted,withdrawn,saved,register,insert,rollback,cleanup⟩ := sourceRedSeqInsertionRun_rejectedTrace run rejected
  have registerBody := sourceCallerInsertionRegisterLoop_repeatedFresh memory differentDictionaries succTyped predTyped absent predAbsent register
  obtain ⟨s,p,sRead,pRead,sEmpty,pEmpty,sOwned,pOwned⟩ := sourceCallerInsertionRegisterRun_freshSets memory differentDictionaries registerBody
  have registeredMemory := sourceCallerInsertionRegisterRun_memory memory registerBody
  have sourceNoEdge : nativeIntSetContains registered.heap (.reference s) node = some false := by simp [nativeIntSetContains,sEmpty]
  have targetNoEdge : nativeIntSetContains registered.heap (.reference p) node = some false := by simp [nativeIntSetContains,pEmpty]
  have sRecovered := sourceRedSeqInsertionRollbackRun_emptyGraphSet registeredMemory sRead pRead sourceNoEdge targetNoEdge sOwned sEmpty insert rollback
  have pRecovered := sourceRedSeqInsertionRollbackRun_emptyGraphSet registeredMemory sRead pRead sourceNoEdge targetNoEdge pOwned pEmpty insert rollback
  have reads := sourceCallerEdgeRun_beforeDfsReads (sourceRedSeqInsertionRollbackRun_beforeReads rollback) insert
  have restored := sourceRedSeqInsertionRollbackRun_beforeEdgeData registeredMemory reads insert rollback
  have currentS : readSubscript withdrawn.heap (.reference layout.successors) (.integer node) = some (.reference s) := by simpa only [readSubscript,restored.2.2.2.2.1] using sRead
  have currentP : readSubscript withdrawn.heap (.reference layout.predecessors) (.integer node) = some (.reference p) := by simpa only [readSubscript,restored.2.2.2.2.2] using pRead
  have notRoot : node ≠ 1 := by intro same; subst node; exact rootPresent absent
  have firstGuard := sourceCallerInsertionCleanupGuard_empty notRoot (sourceGraphKeyContains_reference restored.1.storage.successors.typed currentS) currentS currentP sRecovered pRecovered
  have oldMembers := sourceRedSeqInsertionRun_rejectedOldGraphMembership memory register sRead pRead sourceNoEdge targetNoEdge insert rollback cleanup
  cases cleanup with
  | skip guard tail => rw [firstGuard] at guard; cases guard
  | @remove _ _ _ cleaned _ guard head tail =>
    obtain ⟨entries,order,typed⟩ := restored.1.storage.successors.typed
    obtain ⟨predEntries,predOrder,predTyped⟩ := restored.1.storage.predecessors.typed
    have deleted := sourceCallerInsertionCleanupRun_graphObjects restored.1 differentDictionaries typed predTyped head
    have keyAbsent : sourceGraphKeyContains cleaned.heap layout.successors node = some false := by simp [sourceGraphKeyContains,deleted.1]
    have secondGuard := sourceCallerInsertionCleanupGuard_absent (pred := layout.predecessors) keyAbsent
    cases tail with
    | skip guard tail => cases tail; exact ⟨registered,inserted,withdrawn,saved,registerBody,insert,rollback,head,oldMembers⟩
    | remove guard second tail => rw [secondGuard] at guard; cases guard

end LNF.Reducible.DfsD3
