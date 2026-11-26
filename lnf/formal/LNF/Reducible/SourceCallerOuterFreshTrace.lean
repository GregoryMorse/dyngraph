module

public import LNF.Reducible.SourceCallerOuterRegistration

public section

/-! Actual outer two-fresh/repeated caller traces. Current empty sets force
    cleanup, second current key determines repeated skip. Old membership follows
    actual register/rollback/cleanup frames, never an unchanged after premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceGraphKeyContains_reference {heap : Heap} {dictionary cell : Nat} {node : Int}
    (typed : ∃ entries order, heap dictionary = some (.dictionary entries order))
    (read : readSubscript heap (.reference dictionary) (.integer node) = some (.reference cell)) :
    sourceGraphKeyContains heap dictionary node = some true := by
  obtain ⟨entries,order,actual⟩ := typed
  have entry : entries node = some (.reference cell) := by simpa [readSubscript,actual] using read
  simp [sourceGraphKeyContains,actual,entry]

theorem sourceCallerInsertionCleanupRun_otherKeys {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node key : Int}
    (memory : SourceJointCallerMemory before layout) (differentDictionaries : layout.successors ≠ layout.predecessors) (different : key ≠ node)
    (run : SourceCallerInsertionCleanupRun layout node before after) :
    readSubscript after.heap (.reference layout.successors) (.integer key) = readSubscript before.heap (.reference layout.successors) (.integer key) ∧
    readSubscript after.heap (.reference layout.predecessors) (.integer key) = readSubscript before.heap (.reference layout.predecessors) (.integer key) := by
  obtain ⟨succEntries,succOrder,succTyped⟩ := memory.storage.successors.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := memory.storage.predecessors.typed
  have result := sourceCallerInsertionCleanupRun_graphObjects memory differentDictionaries succTyped predTyped run
  simp [readSubscript,result.1,result.2,succTyped,predTyped,different]

theorem sourceRedSeqInsertionRollbackRun_graphSetOwners {before inserted after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {saved : DfsSnapshotPayload} {source target : Int}
    (memory : SourceJointCallerMemory before layout)
    (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target before inserted)
    (rollback : SourceRedSeqInsertionRollbackRun layout capture source target saved inserted after) :
    ∀ cell, before.owners cell = some graphSuccessorRole → after.owners cell = before.owners cell := by
  obtain ⟨checked,frame,current,withdraw⟩ := sourceRedSeqInsertionRollbackRun_graphPrefix (sourceJointCallerMemory_edge memory insert) rollback
  intro cell owned
  have insertedOwned : inserted.owners cell = some graphSuccessorRole := by rw [sourceCallerEdgeRun_owners insert]; exact owned
  have middle := (frame cell graphSuccessorRole insertedOwned (by simp [GraphPayloadRegion,graphSuccessorRole])).2
  exact (congrArg (fun owners => owners cell) (sourceCallerEdgeRun_owners withdraw)).trans
    (middle.trans (congrArg (fun owners => owners cell) (sourceCallerEdgeRun_owners insert)))

theorem sourceCallerInsertionRegisterTwoRuns_freshSets {before first after : OwnedHeap} {layout : SourceRedSeqStateLayout} {source target : Int}
    (memory : SourceJointCallerMemory before layout) (differentDictionaries : layout.successors ≠ layout.predecessors) (different : source ≠ target)
    (firstRun : SourceCallerInsertionRegisterRun layout source before first)
    (secondRun : SourceCallerInsertionRegisterRun layout target first after) :
    ∃ sA pA sB pB,
      readSubscript after.heap (.reference layout.successors) (.integer source) = some (.reference sA) ∧
      readSubscript after.heap (.reference layout.predecessors) (.integer source) = some (.reference pA) ∧
      readSubscript after.heap (.reference layout.successors) (.integer target) = some (.reference sB) ∧
      readSubscript after.heap (.reference layout.predecessors) (.integer target) = some (.reference pB) ∧
      after.heap sA = some (.set []) ∧ after.heap pA = some (.set []) ∧ after.heap sB = some (.set []) ∧ after.heap pB = some (.set []) ∧
      after.owners sA = some graphSuccessorRole ∧ after.owners pA = some graphSuccessorRole ∧
      after.owners sB = some graphSuccessorRole ∧ after.owners pB = some graphSuccessorRole := by
  obtain ⟨sA,pA,sReadA,pReadA,sEmptyA,pEmptyA,sOwnedA,pOwnedA⟩ := sourceCallerInsertionRegisterRun_freshSets memory differentDictionaries firstRun
  have firstMemory := sourceCallerInsertionRegisterRun_memory memory firstRun
  obtain ⟨sB,pB,sReadB,pReadB,sEmptyB,pEmptyB,sOwnedB,pOwnedB⟩ := sourceCallerInsertionRegisterRun_freshSets firstMemory differentDictionaries secondRun
  have reads := sourceCallerInsertionRegisterRun_otherKeys firstMemory differentDictionaries different secondRun
  have frame := sourceCallerInsertionRegisterRun_oldSets firstMemory secondRun
  have sFrame := frame sA graphSuccessorRole sOwnedA rfl
  have pFrame := frame pA graphSuccessorRole pOwnedA rfl
  exact ⟨sA,pA,sB,pB,reads.1.trans sReadA,reads.2.trans pReadA,sReadB,pReadB,
    sFrame.1.trans sEmptyA,pFrame.1.trans pEmptyA,sEmptyB,pEmptyB,
    sFrame.2.trans sOwnedA,pFrame.2.trans pOwnedA,sOwnedB,pOwnedB⟩

theorem sourceRedSeqInsertionRun_rejectedOldGraphMembership {before registered inserted withdrawn after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {saved : DfsSnapshotPayload} {source target : Int} {successor predecessor : Nat}
    (memory : SourceJointCallerMemory before layout)
    (register : SourceCallerInsertionRegisterLoop layout [source,target] before registered)
    (successorRead : readSubscript registered.heap (.reference layout.successors) (.integer source) = some (.reference successor))
    (predecessorRead : readSubscript registered.heap (.reference layout.predecessors) (.integer target) = some (.reference predecessor))
    (successorAbsent : nativeIntSetContains registered.heap (.reference successor) target = some false)
    (predecessorAbsent : nativeIntSetContains registered.heap (.reference predecessor) source = some false)
    (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target registered inserted)
    (rollback : SourceRedSeqInsertionRollbackRun layout capture source target saved inserted withdrawn)
    (cleanup : SourceCallerInsertionCleanupLoop layout [source,target] withdrawn after) :
    ∀ cell, before.owners cell = some graphSuccessorRole → nativeSetMembers after.heap cell = nativeSetMembers before.heap cell := by
  have registerFrame := sourceCallerInsertionRegisterLoop_oldSets memory register
  have registeredMemory := sourceCallerInsertionRegisterLoop_memory memory register
  have members := sourceRedSeqInsertionRollbackRun_graphMembership registeredMemory successorRead predecessorRead successorAbsent predecessorAbsent insert rollback
  have owners := sourceRedSeqInsertionRollbackRun_graphSetOwners registeredMemory insert rollback
  have withdrawnMemory := (sourceRedSeqInsertionRollbackRun_result (sourceJointCallerMemory_edge registeredMemory insert) rollback).1
  have cleanupFrame := sourceCallerInsertionCleanupLoop_oldSets withdrawnMemory cleanup
  intro cell owned
  have registeredFrame := registerFrame cell graphSuccessorRole owned rfl
  have registeredOwned := registeredFrame.2.trans owned
  have withdrawnOwned := (owners cell registeredOwned).trans registeredOwned
  have finalFrame := cleanupFrame cell graphSuccessorRole withdrawnOwned rfl
  funext candidate
  simpa only [nativeSetMembers,nativeIntSetContains,finalFrame.1,registeredFrame.1] using congrFun (members cell registeredOwned) candidate

end LNF.Reducible.DfsD3
