module

public import LNF.Reducible.SourceCallerFreshRejectedOriginalSnapshot

public section

/-! Ordinary BEFORE closed-key graph data derives missing-edge absence.
    Existing endpoint queries/incoming witnesses follow SAME registration,
    rejecting probe/restore/mutable crosscheck/withdraw and fresh cleanup. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem nativeGraphSet_absentClosedKey {heap : Heap} {cell dictionary : Nat} {missing : Int} {values : List Value}
    (typed : heap cell = some (.set values))
    (absent : sourceGraphKeyContains heap dictionary missing = some false)
    (closed : ∀ member, nativeIntSetContains heap (.reference cell) member = some true → sourceGraphKeyContains heap dictionary member = some true) :
    nativeIntSetContains heap (.reference cell) missing = some false := by
  by_cases member : Value.integer missing ∈ values
  · have contradiction := closed missing (by simp [nativeIntSetContains,typed,member])
    rw [absent] at contradiction
    cases contradiction
  · simp [nativeIntSetContains,typed,member]

theorem sourceCallerRegisterRollback_existingReads {before registered inserted withdrawn : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {saved : DfsSnapshotPayload} {source target fresh peer : Int} {peerSuccessor successor predecessor : Nat}
    (memory : SourceJointCallerMemory before layout) (differentDictionaries : layout.successors ≠ layout.predecessors) (different : peer ≠ fresh)
    (peerRead : readSubscript before.heap (.reference layout.successors) (.integer peer) = some (.reference peerSuccessor))
    (incoming : peer = 1 ∨ ∃ cell witness, readSubscript before.heap (.reference layout.predecessors) (.integer peer) = some (.reference cell) ∧ nativeIntSetContains before.heap (.reference cell) witness = some true)
    (register : SourceCallerInsertionRegisterRun layout fresh before registered)
    (successorRead : readSubscript registered.heap (.reference layout.successors) (.integer source) = some (.reference successor))
    (predecessorRead : readSubscript registered.heap (.reference layout.predecessors) (.integer target) = some (.reference predecessor))
    (successorAbsent : nativeIntSetContains registered.heap (.reference successor) target = some false)
    (predecessorAbsent : nativeIntSetContains registered.heap (.reference predecessor) source = some false)
    (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target registered inserted)
    (rollback : SourceRedSeqInsertionRollbackRun layout capture source target saved inserted withdrawn) :
    readSubscript withdrawn.heap (.reference layout.successors) (.integer peer) = some (.reference peerSuccessor) ∧
      (peer = 1 ∨ ∃ cell witness, readSubscript withdrawn.heap (.reference layout.predecessors) (.integer peer) = some (.reference cell) ∧ nativeIntSetContains withdrawn.heap (.reference cell) witness = some true) := by
  have registeredMemory := sourceCallerInsertionRegisterRun_memory memory register
  have reads := sourceCallerEdgeRun_beforeDfsReads (sourceRedSeqInsertionRollbackRun_beforeReads rollback) insert
  have restored := sourceRedSeqInsertionRollbackRun_beforeEdgeData registeredMemory reads insert rollback
  have queries := sourceCallerInsertionRegisterRun_otherKeys memory differentDictionaries different register
  have currentPeer : readSubscript withdrawn.heap (.reference layout.successors) (.integer peer) = some (.reference peerSuccessor) := by
    simpa only [readSubscript,restored.2.2.2.2.1] using queries.1.trans peerRead
  refine ⟨currentPeer,?_⟩
  rcases incoming with root | nonempty
  · exact Or.inl root
  · obtain ⟨cell,witness,oldRead,oldMember⟩ := nonempty
    obtain ⟨actual,values,reference,owned,typed⟩ := memory.storage.predecessors.cells peer (.reference cell) oldRead
    have same : cell = actual := Value.reference.inj reference
    rw [← same] at owned
    have oldFrame := sourceCallerInsertionRegisterRun_oldSets memory register cell graphSuccessorRole owned rfl
    have registeredOwned := oldFrame.2.trans owned
    have registeredMember : nativeSetMembers registered.heap cell witness := by
      simpa only [nativeSetMembers,nativeIntSetContains,oldFrame.1] using oldMember
    have members := sourceRedSeqInsertionRollbackRun_graphMembership registeredMemory successorRead predecessorRead successorAbsent predecessorAbsent insert rollback
    have currentMember : nativeSetMembers withdrawn.heap cell witness := by rw [members cell registeredOwned]; exact registeredMember
    have currentRead : readSubscript withdrawn.heap (.reference layout.predecessors) (.integer peer) = some (.reference cell) := by
      simpa only [readSubscript,restored.2.2.2.2.2] using queries.2.trans oldRead
    exact Or.inr ⟨cell,witness,currentRead,currentMember⟩

theorem sourceCallerInsertionCleanupRun_existingReads {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {fresh peer : Int} {peerSuccessor : Nat}
    (memory : SourceJointCallerMemory before layout) (differentDictionaries : layout.successors ≠ layout.predecessors) (different : peer ≠ fresh)
    (peerRead : readSubscript before.heap (.reference layout.successors) (.integer peer) = some (.reference peerSuccessor))
    (incoming : peer = 1 ∨ ∃ cell witness, readSubscript before.heap (.reference layout.predecessors) (.integer peer) = some (.reference cell) ∧ nativeIntSetContains before.heap (.reference cell) witness = some true)
    (run : SourceCallerInsertionCleanupRun layout fresh before after) :
    readSubscript after.heap (.reference layout.successors) (.integer peer) = some (.reference peerSuccessor) ∧
      (peer = 1 ∨ ∃ cell witness, readSubscript after.heap (.reference layout.predecessors) (.integer peer) = some (.reference cell) ∧ nativeIntSetContains after.heap (.reference cell) witness = some true) := by
  have queries := sourceCallerInsertionCleanupRun_otherKeys memory differentDictionaries different run
  refine ⟨queries.1.trans peerRead,?_⟩
  rcases incoming with root | nonempty
  · exact Or.inl root
  · obtain ⟨cell,witness,oldRead,oldMember⟩ := nonempty
    obtain ⟨actual,values,reference,owned,typed⟩ := memory.storage.predecessors.cells peer (.reference cell) oldRead
    have same : cell = actual := Value.reference.inj reference
    rw [← same] at owned
    have frame := sourceCallerInsertionCleanupRun_oldSets memory run cell graphSuccessorRole owned rfl
    have currentMember : nativeIntSetContains after.heap (.reference cell) witness = some true := by
      simpa only [nativeIntSetContains,frame.1] using oldMember
    exact Or.inr ⟨cell,witness,queries.2.trans oldRead,currentMember⟩

theorem sourceCallerInsertionCleanupGuard_existingReads {heap : Heap} {succ pred peerSuccessor : Nat} {peer : Int}
    (typed : ∃ entries order, heap succ = some (.dictionary entries order))
    (peerRead : readSubscript heap (.reference succ) (.integer peer) = some (.reference peerSuccessor))
    (incoming : peer = 1 ∨ ∃ cell witness, readSubscript heap (.reference pred) (.integer peer) = some (.reference cell) ∧ nativeIntSetContains heap (.reference cell) witness = some true) :
    sourceCallerInsertionCleanupGuard heap succ pred peer = some false := by
  rcases incoming with root | nonempty
  · subst peer; exact sourceCallerInsertionCleanupGuard_root
  · obtain ⟨cell,witness,read,member⟩ := nonempty
    exact sourceCallerInsertionCleanupGuard_incoming (sourceGraphKeyContains_reference typed peerRead) read member

end LNF.Reducible.DfsD3
