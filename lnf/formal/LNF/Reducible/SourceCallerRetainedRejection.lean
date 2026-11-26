module

import LNF.Reducible.SourceInsertionExistingRollback
public import LNF.Reducible.SourceCallerFixedVertexEntry

public section

/-! Complete rejected caller on existing fixed vertices retained by root or
BEFORE incidence, in either graph direction. Actual cleanup is derived skipped. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerInsertionCleanupLoop_asRootDeletion {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (run : SourceCallerInsertionCleanupLoop layout nodes before after) :
    SourceCallerDeletionCleanupLoop layout 1 nodes before after := by
  induction run with
  | done state => exact .done state
  | skip guard tail ih => exact .skip guard ih
  | remove guard head tail ih => exact .remove guard head ih

theorem sourceRedSeqInsertionRun_retainedRejectedOriginalData {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {source target : Int} {outcome : SourceRedSeqInsertionOutcome} {successor predecessor : Nat}
    (memory : SourceJointCallerMemory before layout)
    (present : ∀ node, node ∈ [source,target] → sourceGraphKeyContains before.heap layout.successors node = some true)
    (retained : ∀ node ∈ [source,target], node = 1 ∨ ∃ dictionary cell neighbor,
      (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
      readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers before.heap cell neighbor)
    (successorRead : readSubscript before.heap (.reference layout.successors) (.integer source) = some (.reference successor))
    (predecessorRead : readSubscript before.heap (.reference layout.predecessors) (.integer target) = some (.reference predecessor))
    (successorAbsent : nativeIntSetContains before.heap (.reference successor) target = some false)
    (predecessorAbsent : nativeIntSetContains before.heap (.reference predecessor) source = some false)
    (run : SourceRedSeqInsertionRun layout capture source target before after outcome) (rejected : outcome = .returned false) :
    ∃ data, SourceJointCallerMemory after layout ∧
      DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧
      DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧
      after.heap layout.dfs.tree = before.heap layout.dfs.tree ∧ SourceLnfStateFrame before after layout.lnf ∧
      after.heap layout.successors = before.heap layout.successors ∧ after.heap layout.predecessors = before.heap layout.predecessors ∧
      (∀ address, before.owners address = some graphSuccessorRole →
        nativeSetMembers after.heap address = nativeSetMembers before.heap address) := by
  obtain ⟨registered,inserted,withdrawn,data,register,insert,rollback,cleanup⟩ := sourceRedSeqInsertionRun_rejectedTrace run rejected
  have noRegister := sourceCallerInsertionRegisterLoop_present present register
  subst registered
  have reads := sourceCallerEdgeRun_beforeDfsReads (sourceRedSeqInsertionRollbackRun_beforeReads rollback) insert
  have restored := sourceRedSeqInsertionRollbackRun_beforeEdgeData memory reads insert rollback
  have members := sourceRedSeqInsertionRollbackRun_graphMembership memory successorRead predecessorRead successorAbsent predecessorAbsent insert rollback
  have currentRetained : ∀ node ∈ [source,target], node = 1 ∨ ∃ dictionary cell neighbor,
      (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
      readSubscript withdrawn.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers withdrawn.heap cell neighbor := by
    intro node member
    rcases retained node member with root | ⟨dictionary,cell,neighbor,selected,read,incident⟩
    · exact Or.inl root
    · have owner := sourceCallerGraphReference_owned memory selected read
      have dictionarySame : withdrawn.heap dictionary = before.heap dictionary := by
        rcases selected with rfl | rfl
        · exact restored.2.2.2.2.1
        · exact restored.2.2.2.2.2
      have currentMember : nativeSetMembers withdrawn.heap cell neighbor := by
        rw [members cell owner]
        exact incident
      exact Or.inr ⟨dictionary,cell,neighbor,selected,
        by simpa only [readSubscript,dictionarySame] using read,currentMember⟩
  have noCleanup := sourceCallerDeletionCleanupLoop_nonisolated restored.1 currentRetained
    (sourceCallerInsertionCleanupLoop_asRootDeletion cleanup)
  subst after
  exact ⟨data,restored.1,reads,restored.2.1,restored.2.2.1,restored.2.2.2.1,
    restored.2.2.2.2.1,restored.2.2.2.2.2,members⟩

end LNF.Reducible.DfsD3
